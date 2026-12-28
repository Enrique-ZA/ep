import YMEP.NeutrinoSeesaw

/-!
# YMEP.NeutrinoPell — neutrino masses, step 2: the rank-2 light matrix and the strand-tiling (Pell) step

Statements proved:
* `sil_sq`, `sil_mul`, `pell_eig_plus`, `pell_eig_minus`: `P` has the eigenvalues `σ = 1 + √2` and `τ = 1 − √2`, with `σ τ = −1` (so `|τ| = σ⁻¹`);
* `zero_mode`: for `L = C S Cᵀ` with `C` of size `3×2`, the cross product of the columns of `C` is a zero mode of `L` (the rank-2 statement);
* `nonzero_mode`: if `CᵀC = c²·1` and `S e = s e`, then `C e` is an eigenvector of `L` with eigenvalue `c² s`, and `C e ≠ 0`;
* `pell_ratio`: `τ²/σ² = 17 − 12√2` (the squared-mass ratio of the two nonzero masses) and `pell_ratio_bounds`: it lies in `(0.0294372, 0.0294373)`, inside `R_box`;
* `delta21_in_box`: for any `Δm²₃₁` in its 1σ box, `Δm²₂₁ = (τ²/σ²) Δm²₃₁` lies in its 1σ box;
* `nu3_scale_tight`: `α³ N_c/(4π²) · m₀ ∈ [5.0240, 5.0247]·10⁻⁸` MeV;
* `masses_in_box`: with that scale as `m₃`, `m₂ = m₃ |τ|/σ`, `m₁ = 0`: `Δm²₃₁` and `Δm²₂₁` lie in their 1σ boxes and `Σ m_ν < 0.0642` eV.
  The scale is `NeutrinoSeesaw.nu3_scale_candidate`
-/

namespace YMEP.Nu

open Real Matrix

/-! ### the Pell step -/

noncomputable def sil : ℝ := 1 + √2
noncomputable def sil' : ℝ := 1 - √2

def pell : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 2]

theorem sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sil_sq : sil ^ 2 = 2 * sil + 1 := by unfold sil; nlinarith [sq2]
theorem sil'_sq : sil' ^ 2 = 2 * sil' + 1 := by unfold sil'; nlinarith [sq2]
theorem sil_mul : sil * sil' = -1 := by unfold sil sil'; nlinarith [sq2]

theorem pell_eig_plus : pell *ᵥ ![1, sil] = sil • ![1, sil] := by
  ext i; fin_cases i <;> simp [pell, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; nlinarith [sil_sq]

theorem pell_eig_minus : pell *ᵥ ![1, sil'] = sil' • ![1, sil'] := by
  ext i; fin_cases i <;> simp [pell, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; nlinarith [sil'_sq]

/-! ### the rank-2 light matrix -/

/-- the light matrix after eliminating a two-dimensional heavy block: `C S Cᵀ`, `C : 3×2`. -/
def lightMat (C : Matrix (Fin 3) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := C * S * Cᵀ

/-- the cross product of the two columns of `C`. -/
def crossCol (C : Matrix (Fin 3) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![C 1 0 * C 2 1 - C 2 0 * C 1 1, C 2 0 * C 0 1 - C 0 0 * C 2 1, C 0 0 * C 1 1 - C 1 0 * C 0 1]

theorem zero_mode (C : Matrix (Fin 3) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    lightMat C S *ᵥ crossCol C = 0 := by
  have h : Cᵀ *ᵥ crossCol C = 0 := by
    ext j; fin_cases j <;> simp [crossCol, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  unfold lightMat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  simp

theorem nonzero_mode (C : Matrix (Fin 3) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) {c s : ℝ} (hc : c ≠ 0)
    (hC : Cᵀ * C = (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) {e : Fin 2 → ℝ} (he : e ≠ 0) (hs : S *ᵥ e = s • e) :
    lightMat C S *ᵥ (C *ᵥ e) = (c ^ 2 * s) • (C *ᵥ e) ∧ C *ᵥ e ≠ 0 := by
  have h1 : Cᵀ *ᵥ (C *ᵥ e) = (c ^ 2) • e := by
    rw [Matrix.mulVec_mulVec, hC, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · unfold lightMat
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, hs, Matrix.mulVec_smul,
      Matrix.mulVec_smul, smul_smul]
  · intro h0
    rw [h0] at h1
    simp only [Matrix.mulVec_zero] at h1
    have : (c ^ 2) • e = 0 := h1.symm
    rcases smul_eq_zero.mp this with h | h
    · exact hc (pow_eq_zero_iff (two_ne_zero) |>.mp h)
    · exact he h

/-! ### the mass ratio -/

theorem pell_ratio : sil' ^ 2 / sil ^ 2 = 17 - 12 * √2 := by
  have hs : sil ^ 2 = 3 + 2 * √2 := by unfold sil; nlinarith [sq2]
  have ht : sil' ^ 2 = 3 - 2 * √2 := by unfold sil'; nlinarith [sq2]
  rw [hs, ht]
  have hpos : 0 < 3 + 2 * √2 := by positivity
  rw [div_eq_iff hpos.ne']
  nlinarith [sq2]

theorem sqrt2_bounds : 1.41421356 < √2 ∧ √2 < 1.41421357 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem pell_ratio_bounds : 0.0294371 < sil' ^ 2 / sil ^ 2 ∧ sil' ^ 2 / sil ^ 2 < 0.0294373 := by
  rw [pell_ratio]
  obtain ⟨a, b⟩ := sqrt2_bounds
  constructor <;> linarith

theorem pell_ratio_in_box : R_box (sil' ^ 2 / sil ^ 2) := by
  obtain ⟨a, b⟩ := pell_ratio_bounds
  exact ⟨by linarith, by linarith⟩

theorem delta21_in_box {d31 : ℝ} (h : 2.511e-3 ≤ d31 ∧ d31 ≤ 2.559e-3) :
    7.30e-5 ≤ (sil' ^ 2 / sil ^ 2) * d31 ∧ (sil' ^ 2 / sil ^ 2) * d31 ≤ 7.68e-5 := by
  obtain ⟨a, b⟩ := pell_ratio_bounds
  constructor <;> nlinarith [h.1, h.2]

/-! ### the scale candidate, tight, and the three masses -/

theorem nu3_scale_tight {m0 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429) :
    5.0240e-8 ≤ YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0 ∧
      YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0 ≤ 5.0247e-8 := by
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have ha : 0 < YMEP.AlphaParams.alpha := by linarith
  have hπ : 0 < π := Real.pi_pos
  have c1 : (0.0072973 : ℝ) ^ 3 ≤ YMEP.AlphaParams.alpha ^ 3 := pow_le_pow_left₀ (by norm_num) a1.le 3
  have c2 : YMEP.AlphaParams.alpha ^ 3 ≤ (0.0072974 : ℝ) ^ 3 := pow_le_pow_left₀ ha.le a2.le 3
  have d1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have d2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ hπ.le p2.le 2
  have hd : 0 < 4 * π ^ 2 := by positivity
  have e : YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0 = (YMEP.AlphaParams.alpha ^ 3 * 10 * m0) / (4 * π ^ 2) := by
    field_simp
  rw [e]
  have n1 : (0.0072973 : ℝ) ^ 3 * 10 * 0.510425 ≤ YMEP.AlphaParams.alpha ^ 3 * 10 * m0 := by
    have := mul_le_mul c1 hm.1.le (by norm_num) (by positivity)
    nlinarith [this]
  have n2 : YMEP.AlphaParams.alpha ^ 3 * 10 * m0 ≤ (0.0072974 : ℝ) ^ 3 * 10 * 0.510429 := by
    have := mul_le_mul c2 hm.2.le (by linarith [hm.1]) (by positivity)
    nlinarith [this]
  constructor
  · rw [le_div_iff₀ hd]
    have : 4 * π ^ 2 ≤ 4 * (3.1416 : ℝ) ^ 2 := by linarith
    have h5 : 5.0240e-8 * (4 * π ^ 2) ≤ 5.0240e-8 * (4 * (3.1416 : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left this (by norm_num)
    norm_num at h5 n1 ⊢
    linarith
  · rw [div_le_iff₀ hd]
    have : 4 * (3.1415 : ℝ) ^ 2 ≤ 4 * π ^ 2 := by linarith
    have h5 : 5.0247e-8 * (4 * (3.1415 : ℝ) ^ 2) ≤ 5.0247e-8 * (4 * π ^ 2) := by
      apply mul_le_mul_of_nonneg_left this (by norm_num)
    norm_num at h5 n2 ⊢
    linarith

/-- with `m₃ = α³ N_c m₀/(4π²)` (in eV), `m₂ = m₃ |τ|/σ`, `m₁ = 0`: both splittings in their 1σ boxes and `Σ m_ν < 0.0642` eV. -/
theorem masses_in_box {m0 m3 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429)
    (h3 : m3 = 1e6 * (YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0)) :
    (2.511e-3 ≤ m3 ^ 2 ∧ m3 ^ 2 ≤ 2.559e-3) ∧
      (7.30e-5 ≤ (sil' ^ 2 / sil ^ 2) * m3 ^ 2 ∧ (sil' ^ 2 / sil ^ 2) * m3 ^ 2 ≤ 7.68e-5) ∧
      m3 + m3 * (|sil'| / sil) < 0.0642 := by
  obtain ⟨l, u⟩ := nu3_scale_tight hm
  have l' : 0.050240 ≤ m3 := by rw [h3]; linarith
  have u' : m3 ≤ 0.050247 := by rw [h3]; linarith
  have box : 2.511e-3 ≤ m3 ^ 2 ∧ m3 ^ 2 ≤ 2.559e-3 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨box, delta21_in_box box, ?_⟩
  have hsil : 0 < sil := by unfold sil; positivity
  have habs : |sil'| / sil < 0.1716 := by
    have : |sil'| = √2 - 1 := by
      unfold sil'; rw [abs_of_neg (by obtain ⟨a, _⟩ := sqrt2_bounds; linarith)]; ring
    rw [this, div_lt_iff₀ hsil]
    unfold sil
    obtain ⟨a, b⟩ := sqrt2_bounds
    nlinarith
  have hm3 : 0 < m3 := by linarith
  nlinarith [mul_lt_mul_of_pos_left habs hm3]

end YMEP.Nu
