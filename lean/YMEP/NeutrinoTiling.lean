import YMEP.NeutrinoPell

/-!
# YMEP.NeutrinoTiling — neutrino masses, step 3: the derivation of H1–H3 and the light spectrum

V3TODO 6.2a.  The pattern step (`NeutrinoPell`) uses (H1) a heavy block of the dimension of the strand-index pair, (H2) the block `κ P` with the strand step matrix `P = [[0,1],[1,2]]`, (H3) couplings with `CᵀC = c²·1`.  This file derives them:

* **H1, H2 (the strand step is the transfer matrix of the strand tiling).** A strand of length `n` is covered by cells of two kinds (length 1) and bonds (length 2).
  The tilings are counted by the Pell numbers, `|T_n| = Pell(n+1)` (`card_tilings`), and the integer matrix `P` is the transfer matrix of these tilings:
  `Pⁿ⁺¹ = [[Pell n, Pell(n+1)],[Pell(n+1), Pell(n+2)]]` (`pell_pow`).  The two components of the state `(a, b)` are the counts of tilings of two consecutive lengths:
  the transfer space has dimension 2 (the two boundary states), the dimension of the heavy block.
* **H3 (isometric couplings).** If the couplings are a common strength `c` times an orthogonal change of basis restricted to a plane, `C = c·W·E` with `WᵀW = 1`,
  then `CᵀC = c²·1` (`orth_isometry`); the orientation of `W` is free and does not enter the masses.
* **The light spectrum.** For `CᵀC = c²·1` and heavy block `M_R = κ·P` (`κ > 0`), the light matrix `−C M_R⁻¹ Cᵀ` has the eigenvalues `0`, `−(c²/κ)(√2 − 1)`, `+(c²/κ)(√2 + 1)`
  (`light_spectrum`): magnitudes `0 : s/σ : sσ` with `s = c²/κ` and `σ = 1 + √2`.
* `pellInv_mul`: `P⁻¹ = [[−2,1],[1,0]]` is the inverse of `P` (`det P = −1`).
-/

namespace YMEP.Nu

open Real Matrix

/-! ### the tilings of a strand -/

inductive Tile | cellA | cellB | bond
  deriving DecidableEq

def Tile.size : Tile → ℕ
  | .cellA => 1
  | .cellB => 1
  | .bond => 2

/-- all tilings of a strand of length `n` by cells of two kinds (length 1) and bonds (length 2). -/
def tilings : ℕ → List (List Tile)
  | 0 => [[]]
  | 1 => [[Tile.cellA], [Tile.cellB]]
  | n + 2 => ((tilings (n + 1)).map (fun t => Tile.cellA :: t)) ++ ((tilings (n + 1)).map (fun t => Tile.cellB :: t))
      ++ ((tilings n).map (fun t => Tile.bond :: t))

def pellN : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellN (n + 1) + pellN n

theorem card_tilings (n : ℕ) : (tilings n).length = pellN (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [tilings, pellN]
    | 1 => simp [tilings, pellN]
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      simp [tilings, pellN, h1, h0]
      ring

theorem tilings_size (n : ℕ) : ∀ t ∈ tilings n, (t.map Tile.size).sum = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [tilings]
    | 1 => intro t ht; simp [tilings] at ht; rcases ht with rfl | rfl <;> simp [Tile.size]
    | n + 2 =>
      intro t ht
      simp only [tilings, List.mem_append, List.mem_map] at ht
      rcases ht with (⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩) | ⟨t', ht', rfl⟩
      · simp [Tile.size, ih (n + 1) (by omega) t' ht']; omega
      · simp [Tile.size, ih (n + 1) (by omega) t' ht']; omega
      · simp [Tile.size, ih n (by omega) t' ht']; omega

/-! ### the transfer matrix -/

def pellInv : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, 0]

theorem pellInv_mul : pellInv * pell = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pellInv, pell, Matrix.mul_apply, Fin.sum_univ_two]

theorem pell_pow (n : ℕ) :
    pell ^ (n + 1) = !![(pellN n : ℝ), (pellN (n + 1) : ℝ); (pellN (n + 1) : ℝ), (pellN (n + 2) : ℝ)] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [pell, pellN]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pell, pellN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ### the couplings -/

def embed : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

theorem embed_tight : embedᵀ * embed = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed, Matrix.mul_apply, Fin.sum_univ_three]

theorem orth_isometry (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : Wᵀ * W = 1) (c : ℝ) :
    (c • (W * embed))ᵀ * (c • (W * embed)) = (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h : embedᵀ * Wᵀ * (W * embed) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W embed, hW, Matrix.one_mul]
    exact embed_tight
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, sq]

/-! ### the light spectrum -/

theorem pellInv_plus : pellInv *ᵥ ![1, 1 + √2] = (√2 - 1) • ![1, 1 + √2] := by
  ext i; fin_cases i <;> simp [pellInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [sq2]

theorem pellInv_minus : pellInv *ᵥ ![1, 1 - √2] = (-1 - √2) • ![1, 1 - √2] := by
  ext i; fin_cases i <;> simp [pellInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [sq2]

/-- the light matrix for the heavy block `κ·P` (`M_R⁻¹ = (1/κ) P⁻¹`), couplings `C` with `CᵀC = c²·1`:
eigenvalues `0`, `−(c²/κ)(√2 − 1)`, `+(c²/κ)(√2 + 1)`. -/
theorem light_spectrum (C : Matrix (Fin 3) (Fin 2) ℝ) {c κ : ℝ} (hc : c ≠ 0) (_hκ : 0 < κ)
    (hC : Cᵀ * C = (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    let L := lightMat C ((-(1 / κ)) • pellInv)
    L *ᵥ crossCol C = 0 ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ L *ᵥ v = (-(c ^ 2 / κ) * (√2 - 1)) • v) ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ L *ᵥ v = ((c ^ 2 / κ) * (1 + √2)) • v) := by
  intro L
  refine ⟨zero_mode C _, ?_, ?_⟩
  · have he : ((![1, 1 + √2] : Fin 2 → ℝ)) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hs : ((-(1 / κ)) • pellInv) *ᵥ ![1, 1 + √2] = (-(1 / κ) * (√2 - 1)) • ![1, 1 + √2] := by
      rw [Matrix.smul_mulVec, pellInv_plus, smul_smul]
    obtain ⟨h1, h2⟩ := nonzero_mode C ((-(1 / κ)) • pellInv) hc hC he hs
    refine ⟨C *ᵥ ![1, 1 + √2], h2, ?_⟩
    rw [h1]; congr 1; ring
  · have he : ((![1, 1 - √2] : Fin 2 → ℝ)) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hs : ((-(1 / κ)) • pellInv) *ᵥ ![1, 1 - √2] = (-(1 / κ) * (-1 - √2)) • ![1, 1 - √2] := by
      rw [Matrix.smul_mulVec, pellInv_minus, smul_smul]
    obtain ⟨h1, h2⟩ := nonzero_mode C ((-(1 / κ)) • pellInv) hc hC he hs
    refine ⟨C *ᵥ ![1, 1 - √2], h2, ?_⟩
    rw [h1]; congr 1; ring

end YMEP.Nu
