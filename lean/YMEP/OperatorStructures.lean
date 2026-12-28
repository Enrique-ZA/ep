import YMEP.M0FirstPrinciples
import YMEP.MeshIntegers
import YMEP.BirefringenceV2
import YMEP.ResidualDerivations

/-!
# YMEP.OperatorStructures — operators behind `cos²(π/N_c)`, `1 + α(1−D)`, `D = 11`, unit coupling and `c = 1`
-/

namespace YMEP.Ops

open Real

/-! ### Amplitude of the two-strand twist, Alexander polynomial and the Berry weight -/

/-- amplitude `⟨v, diag(1, t)^N v⟩` for `v = (1,1)/√2`. -/
noncomputable def amp (N : ℕ) (t : ℂ) : ℂ := (1 + t ^ N) / 2

theorem amp_eq_alexander (N : ℕ) (t : ℂ) (ht : t + 1 ≠ 0) :
    amp N t = (t + 1) / 2 * YMEP.M0.alexander N t := by
  unfold amp YMEP.M0.alexander
  field_simp
  ring

theorem amp_zero_iff (N : ℕ) : amp N YMEP.M0.zeta10 = 0 ↔ N % 10 = 5 := by
  rw [← YMEP.M0.alexander_zero_iff, amp_eq_alexander N _ YMEP.M0.zeta10_add_one_ne]
  have h : (YMEP.M0.zeta10 + 1) / 2 ≠ 0 := div_ne_zero YMEP.M0.zeta10_add_one_ne two_ne_zero
  constructor
  · intro e; exact (mul_eq_zero.mp e).resolve_left h
  · intro e; rw [e]; ring

/-- `|1 + e^{iθ}|² = 2 + 2 cos θ`. -/
theorem normSq_one_add_exp (θ : ℝ) : Complex.normSq (1 + Complex.exp (θ * Complex.I)) = 2 + 2 * cos θ := by
  rw [Complex.normSq_apply]
  have h1 : (1 + Complex.exp (θ * Complex.I)).re = 1 + cos θ := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have h2 : (1 + Complex.exp (θ * Complex.I)).im = sin θ := by
    rw [Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]; ring
  rw [h1, h2]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- the squared modulus of the `N = 1` amplitude at `ζ_n = e^{2πi/n}` is `cos²(π/n)`. -/
theorem normSq_amp_one (n : ℝ) :
    Complex.normSq (amp 1 (Complex.exp (((2 * π / n : ℝ) : ℂ) * Complex.I))) = cos (π / n) ^ 2 := by
  unfold amp
  rw [pow_one, map_div₀, normSq_one_add_exp]
  have e : Complex.normSq (2 : ℂ) = 4 := by simp; norm_num
  rw [e]
  have h2 : cos (π / n) ^ 2 = 1 / 2 + cos (2 * (π / n)) / 2 := Real.cos_sq (π / n)
  rw [h2, show 2 * (π / n) = 2 * π / n by ring]
  ring

theorem zeta10_eq_exp : YMEP.M0.zeta10 = Complex.exp (((2 * π / 10 : ℝ) : ℂ) * Complex.I) := by
  unfold YMEP.M0.zeta10
  congr 1
  push_cast
  ring

/-- the geometric weight of §3.5, `cos²(π/10)`, is `|amp 1 ζ|²` at the model's phase `ζ = e^{2πi/10}`. -/
theorem normSq_amp_one_ten : Complex.normSq (amp 1 YMEP.M0.zeta10) = cos (π / 10) ^ 2 := by
  rw [zeta10_eq_exp]
  exact normSq_amp_one 10

/-! ### Alexander polynomial from the two-strand Burau matrix -/

def burau2 (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1 - t, t; 1, 0]

theorem burau2_trace (t : ℂ) : Matrix.trace (burau2 t) = 1 - t := by
  simp [burau2, Matrix.trace, Fin.sum_univ_two]

theorem burau2_det (t : ℂ) : (burau2 t).det = -t := by
  simp [burau2, Matrix.det_fin_two]

/-- eigenvalues `1` and `−t`: the reduced Burau representation of `σ` is `(−t)`; for odd `N`, `(1 − (−t)^N)/(1+t)` is the Alexander polynomial used in §4.2. -/
theorem alexander_from_reducedBurau (N : ℕ) (hN : Odd N) (t : ℂ) :
    (1 - (-t) ^ N) / (1 + t) = YMEP.M0.alexander N t := by
  unfold YMEP.M0.alexander
  rw [Odd.neg_pow hN, add_comm 1 t]
  ring_nf

/-! ### The loop factor as the first-order term of a charge determinant -/

/-- `(1 + α)(1 − α)^D`: one self-linking charge `+1` and `D` screening charges `−1`. -/
noncomputable def chargeDet (α : ℝ) (D : ℕ) : ℝ := (1 + α) * (1 - α) ^ D

/-- the charge vector `(+1, −1, …, −1)` of length `D + 1`. -/
def charges (D : ℕ) : Fin (D + 1) → ℝ := Fin.cons 1 (fun _ => -1)

theorem det_charge_matrix (α : ℝ) (D : ℕ) :
    (1 + α • Matrix.diagonal (charges D)).det = chargeDet α D := by
  have e : (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) + α • Matrix.diagonal (charges D) =
      Matrix.diagonal (fun i => 1 + α * charges D i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal_apply_eq]
    · simp [h]
  rw [e, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [charges, chargeDet, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem hasDerivAt_chargeDet (D : ℕ) : HasDerivAt (fun α : ℝ => chargeDet α D) (1 - D) 0 := by
  unfold chargeDet
  have h1 : HasDerivAt (fun α : ℝ => 1 + α) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  have h2 : HasDerivAt (fun α : ℝ => (1 - α) ^ D) (-(D : ℝ) * (1 - 0) ^ (D - 1)) 0 := by
    have h3 : HasDerivAt (fun α : ℝ => 1 - α) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have := h3.pow D
    convert this using 1
    simp
  have := h1.mul h2
  convert this using 1
  simp
  ring

/-- the draft's `β₂ = 1 + α(1−D)` is the first-order term; the exact determinant is bounded below by it minus `Dα²`. -/
theorem chargeDet_ge {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (D : ℕ) :
    1 + α * (1 - D) - D * α ^ 2 ≤ chargeDet α D := by
  unfold chargeDet
  have hb : 1 + (D : ℝ) * (-α) ≤ (1 + -α) ^ D := one_add_mul_le_pow (by linarith) D
  have h1 : (1 : ℝ) + -α = 1 - α := by ring
  rw [h1] at hb
  nlinarith [mul_nonneg hα (by linarith : (0 : ℝ) ≤ 1 + α)]

/-! ### `D = 11` as the number of independent equipartitioned mesh coordinates -/

theorem exchangeable_const {n : ℕ} (w : Fin n → ℝ) (h : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), w (σ i) = w i)
    (i j : Fin n) : w i = w j := by
  have := h (Equiv.swap i j) i
  rw [Equiv.swap_apply_left] at this
  exact this.symm

theorem exchangeable_prod {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (h : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n), w (σ i) = w i) :
    ∏ i, w i = (w ⟨0, hn⟩) ^ n := by
  have : ∀ i, w i = w ⟨0, hn⟩ := fun i => exchangeable_const w h i ⟨0, hn⟩
  simp [this, Finset.prod_const, Finset.card_univ]

/-- a permutation-symmetric weight with per-coordinate value `α` on the normalised-neighbour-state coordinates of the mesh gives `α^11`. -/
theorem alphaD_bond (α : ℝ) (w : Fin YMEP.MeshInt.meshReadouts.bond → ℝ)
    (h : ∀ (σ : Equiv.Perm (Fin YMEP.MeshInt.meshReadouts.bond)) (i : Fin YMEP.MeshInt.meshReadouts.bond), w (σ i) = w i)
    (h0 : w ⟨0, by decide⟩ = α) : ∏ i, w i = α ^ 11 := by
  rw [exchangeable_prod (by decide) w h, h0]
  rfl

/-! ### Unit coupling per parameter from the model's phase symmetry -/

theorem zeta10_ne_one : YMEP.M0.zeta10 ≠ 1 := by
  intro h
  have h5 := (YMEP.M0.zeta_pow_eq_neg_one_iff 5).mpr (by norm_num)
  rw [h, one_pow] at h5
  norm_num at h5

/-- invariance of a mean under the phase `ζ` forces it to vanish (`(ζ − 1) s = 0`). -/
theorem phase_invariant_zero {s : ℂ} (h : YMEP.M0.zeta10 * s = s) : s = 0 := by
  have : (YMEP.M0.zeta10 - 1) * s = 0 := by rw [sub_mul, h]; ring
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr zeta10_ne_one)

/-- the mean `⟨S⟩ = (1 − x)/(1 + x)` of a channel of coupling `x` (Poisson kernel; retrieved). -/
noncomputable def meanS (x : ℝ) : ℝ := (1 - x) / (1 + x)

theorem transmission_of_meanS {x : ℝ} (hx : 0 ≤ x) : 1 - meanS x ^ 2 = YMEP.Resid.transmission x := by
  unfold meanS YMEP.Resid.transmission
  have : (1 + x) ≠ 0 := by linarith
  field_simp
  ring

theorem unit_coupling_of_phase_symmetry {x : ℝ} (hx : 0 ≤ x)
    (h : YMEP.M0.zeta10 * (meanS x : ℂ) = (meanS x : ℂ)) : x = 1 := by
  have h0 := phase_invariant_zero h
  have h1 : meanS x = 0 := by exact_mod_cast h0
  unfold meanS at h1
  have hx1 : (1 + x) ≠ 0 := by linarith
  rw [div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · linarith
  · exact absurd h1 hx1

/-- every independent vertex parameter whose mean is phase-invariant has coupling `1`; the vertex strength is then `10`. -/
theorem vertexStrength_of_phase_symmetry (x : YMEP.BW.VertexParam → ℝ) (hx : ∀ c, 0 ≤ x c)
    (h : ∀ c, YMEP.M0.zeta10 * (meanS (x c) : ℂ) = (meanS (x c) : ℂ)) : ∑ c, x c = 10 := by
  have h1 : ∀ c, x c = 1 := fun c => unit_coupling_of_phase_symmetry (hx c) (h c)
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have := YMEP.BW.card_vertexParam
  rw [this]; norm_num

/-! ### The anomaly coefficient and the minimal rotation -/

/-- anomaly coefficient of a charge assignment: `Σ q²`. -/
def anomalyCoeff {k : ℕ} (q : Fin k → ℤ) : ℤ := ∑ i, q i ^ 2

theorem anomaly_single (q : ℤ) (h : q = 1 ∨ q = -1) : anomalyCoeff (fun _ : Fin 1 => q) = 1 := by
  rcases h with rfl | rfl <;> simp [anomalyCoeff]

theorem anomaly_ge_one {k : ℕ} (q : Fin k → ℤ) (h : ∃ i, q i ≠ 0) : 1 ≤ anomalyCoeff q := by
  obtain ⟨i, hi⟩ := h
  unfold anomalyCoeff
  have h1 : 1 ≤ q i ^ 2 := by nlinarith [sq_pos_of_ne_zero hi, Int.one_le_abs hi, sq_abs (q i)]
  have h2 : q i ^ 2 ≤ ∑ j, q j ^ 2 :=
    Finset.single_le_sum (f := fun j => q j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- with `c ≥ 1` and a non-zero winding the rotation is at least `α/2`. -/
theorem min_rotation (c n : ℤ) (hc : 1 ≤ c) (hn : n ≠ 0) :
    YMEP.AlphaParams.alpha / 2 ≤ |YMEP.BirefV2.betaAxion (c : ℝ) (2 * π * n)| := by
  rw [YMEP.BirefV2.beta_integer_multiple]
  have hα : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
  have h1 : (1 : ℤ) ≤ |c * n| := by
    rw [abs_mul]
    have := Int.one_le_abs hn
    have hc' : (1 : ℤ) ≤ |c| := by rw [abs_of_pos (by omega)]; exact hc
    nlinarith
  have h2 : (1 : ℝ) ≤ |((c * n : ℤ) : ℝ)| := by
    have : ((1 : ℤ) : ℝ) ≤ ((|c * n| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using this
  rw [abs_mul, abs_of_pos (by positivity : 0 < YMEP.AlphaParams.alpha / 2)]
  nlinarith [h2]

end YMEP.Ops
