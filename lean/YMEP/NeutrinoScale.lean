import YMEP.NeutrinoTiling
import YMEP.MeshIntegers

/-!
Statements proved:
* `c²/κ = (α/2π)² m₀/33` for `c = (α/2π) m₀`, `κ = 33 m₀`;
* `s ∈ [2.086, 2.087]·10⁻⁸` MeV;
* `schur_scale_e`, `scale_bounds_tight`, `scaleE_bounds`, `masses_dD_exact`: the denominator is the energy of the intermediate state, `κ = 33 m₀ (1+δ_e)`; `s ∈ [2.0836, 2.0845]·10⁻⁸` MeV; `Δm²₃₁` inside the 1σ ranges of both variants of NuFIT 6.0 Table 1;
* `masses_dD` (bare unit `κ = 33 m₀`): with `m₃ = 10⁶ s (1+√2)`, `m₂ = 10⁶ s (√2−1)` (eV): `Δm²₃₁ = m₃²` and `Δm²₂₁ = m₂²` lie in their 1σ boxes and `m₂ + m₃ < 0.0642` eV.
-/

namespace YMEP.Nu

open Real

/-- the three-dimensional displacement times the eleven bond coordinates. -/
theorem dD_eq : YMEP.MeshInt.meshReadouts.spatial * YMEP.MeshInt.meshReadouts.bond = 33 := by
  have h1 : YMEP.MeshInt.meshReadouts.spatial = 3 := rfl
  have h2 : YMEP.MeshInt.meshReadouts.bond = 11 := rfl
  rw [h1, h2]

noncomputable def scaleS (m0 : ℝ) : ℝ := (YMEP.AlphaParams.alpha / (2 * π)) ^ 2 * m0 / 33

theorem schur_scale (m0 : ℝ) (hm : 0 < m0) :
    ((YMEP.AlphaParams.alpha / (2 * π)) * m0) ^ 2 / (33 * m0) = scaleS m0 := by
  unfold scaleS
  field_simp

theorem scale_bounds {m0 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429) :
    2.086e-8 ≤ scaleS m0 ∧ scaleS m0 ≤ 2.087e-8 := by
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have ha : 0 < YMEP.AlphaParams.alpha := by linarith
  have hπ : 0 < π := Real.pi_pos
  have c1 : (0.0072973 : ℝ) ^ 2 ≤ YMEP.AlphaParams.alpha ^ 2 := pow_le_pow_left₀ (by norm_num) a1.le 2
  have c2 : YMEP.AlphaParams.alpha ^ 2 ≤ (0.0072974 : ℝ) ^ 2 := pow_le_pow_left₀ ha.le a2.le 2
  have d1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have d2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ hπ.le p2.le 2
  have hd : 0 < 4 * π ^ 2 := by positivity
  have e : scaleS m0 = (YMEP.AlphaParams.alpha ^ 2 * m0) / (4 * π ^ 2) / 33 := by
    unfold scaleS; field_simp; ring
  rw [e]
  have n1 : (0.0072973 : ℝ) ^ 2 * 0.510425 ≤ YMEP.AlphaParams.alpha ^ 2 * m0 := by
    have := mul_le_mul c1 hm.1.le (by norm_num) (by positivity)
    nlinarith [this]
  have n2 : YMEP.AlphaParams.alpha ^ 2 * m0 ≤ (0.0072974 : ℝ) ^ 2 * 0.510429 := by
    have := mul_le_mul c2 hm.2.le (by linarith [hm.1]) (by positivity)
    nlinarith [this]
  constructor
  · rw [div_div, le_div_iff₀ (by positivity)]
    have h5 : 2.086e-8 * (4 * π ^ 2 * 33) ≤ 2.086e-8 * (4 * (3.1416 : ℝ) ^ 2 * 33) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    norm_num at h5 n1 ⊢
    linarith
  · rw [div_div, div_le_iff₀ (by positivity)]
    have h5 : 2.087e-8 * (4 * (3.1415 : ℝ) ^ 2 * 33) ≤ 2.087e-8 * (4 * π ^ 2 * 33) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    norm_num at h5 n2 ⊢
    linarith

theorem masses_dD {m0 m2 m3 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429)
    (h3 : m3 = 1e6 * scaleS m0 * (1 + √2)) (h2 : m2 = 1e6 * scaleS m0 * (√2 - 1)) :
    (2.511e-3 ≤ m3 ^ 2 ∧ m3 ^ 2 ≤ 2.559e-3) ∧ (7.30e-5 ≤ m2 ^ 2 ∧ m2 ^ 2 ≤ 7.68e-5) ∧ m2 + m3 < 0.0642 := by
  obtain ⟨l, u⟩ := scale_bounds hm
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have hp3 : 0.050360 ≤ m3 := by rw [h3]; nlinarith
  have hq3 : m3 ≤ 0.050390 := by rw [h3]; nlinarith
  have hp2 : 0.008640 ≤ m2 := by rw [h2]; nlinarith
  have hq2 : m2 ≤ 0.008645 := by rw [h2]; nlinarith
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, by linarith⟩

/-! ### the denominators are the energies of the intermediate states -/

/-- in second-order elimination the numerator is the squared bare vertex amplitude and the denominator is the energy of the intermediate state
(Rayleigh–Schrödinger / Feshbach–Schur: `H_ca (E − H_a)⁻¹ H_ac` with the spectrum of the eliminated block).  The intermediate state excites one unit knot (`N = 1`) in each of the
`d·D = 33` coordinates; its energy is the strand-equation mass `m₀ (1 + δ_e)` (the electron, `BR.electron_mass`), so `κ = 33 m₀ (1 + δ_e)`. -/
noncomputable def scaleE (m0 δe : ℝ) : ℝ := (YMEP.AlphaParams.alpha / (2 * π)) ^ 2 * m0 / (33 * (1 + δe))

theorem schur_scale_e (m0 δe : ℝ) (hm : 0 < m0) (hδ : 0 < 1 + δe) :
    ((YMEP.AlphaParams.alpha / (2 * π)) * m0) ^ 2 / (33 * (m0 * (1 + δe))) = scaleE m0 δe := by
  unfold scaleE
  field_simp

theorem scale_bounds_tight {m0 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429) :
    2.0860e-8 ≤ scaleS m0 ∧ scaleS m0 ≤ 2.0868e-8 := by
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have ha : 0 < YMEP.AlphaParams.alpha := by linarith
  have hπ : 0 < π := Real.pi_pos
  have c1 : (0.0072973 : ℝ) ^ 2 ≤ YMEP.AlphaParams.alpha ^ 2 := pow_le_pow_left₀ (by norm_num) a1.le 2
  have c2 : YMEP.AlphaParams.alpha ^ 2 ≤ (0.0072974 : ℝ) ^ 2 := pow_le_pow_left₀ ha.le a2.le 2
  have d1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have d2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ hπ.le p2.le 2
  have e : scaleS m0 = (YMEP.AlphaParams.alpha ^ 2 * m0) / (4 * π ^ 2) / 33 := by
    unfold scaleS; field_simp; ring
  rw [e]
  have n1 : (0.0072973 : ℝ) ^ 2 * 0.510425 ≤ YMEP.AlphaParams.alpha ^ 2 * m0 := by
    have := mul_le_mul c1 hm.1.le (by norm_num) (by positivity)
    nlinarith [this]
  have n2 : YMEP.AlphaParams.alpha ^ 2 * m0 ≤ (0.0072974 : ℝ) ^ 2 * 0.510429 := by
    have := mul_le_mul c2 hm.2.le (by linarith [hm.1]) (by positivity)
    nlinarith [this]
  constructor
  · rw [div_div, le_div_iff₀ (by positivity)]
    have h5 : 2.0860e-8 * (4 * π ^ 2 * 33) ≤ 2.0860e-8 * (4 * (3.1416 : ℝ) ^ 2 * 33) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    norm_num at h5 n1 ⊢
    linarith
  · rw [div_div, div_le_iff₀ (by positivity)]
    have h5 : 2.0868e-8 * (4 * (3.1415 : ℝ) ^ 2 * 33) ≤ 2.0868e-8 * (4 * π ^ 2 * 33) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith
    norm_num at h5 n2 ⊢
    linarith

theorem scaleE_bounds {m0 δe : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429) (hδ : 0.001119 ≤ δe ∧ δe ≤ 0.001121) :
    2.0836e-8 ≤ scaleE m0 δe ∧ scaleE m0 δe ≤ 2.0845e-8 := by
  obtain ⟨l, u⟩ := scale_bounds_tight hm
  have e : scaleE m0 δe = scaleS m0 / (1 + δe) := by
    unfold scaleE scaleS; field_simp
  rw [e]
  have hp : 0 < 1 + δe := by linarith [hδ.1]
  constructor
  · rw [le_div_iff₀ hp]; nlinarith [hδ.1, hδ.2]
  · rw [div_le_iff₀ hp]; nlinarith [hδ.1, hδ.2]

/-- The effective (zero-energy Schur-complement) masses with `κ = 33 m₀(1 + δ_e)`;
`exact` denotes the specified scale formula, not the full coupled eigenvalues.
The finite-gap correction is bounded in `NeutrinoApprox`.
Results: `Δm²₂₁` and `Δm²₃₁` inside the 1σ ranges of both variants of NuFIT 6.0 Table 1
(without Super-Kamiokande atmospheric data: `Δm²₃₁ ∈ [2.511, 2.559]·10⁻³`; with: `[2.494, 2.534]·10⁻³`; `Δm²₂₁ ∈ [7.30, 7.68]·10⁻⁵`) and `Σ m_ν < 0.0642` eV. -/
theorem masses_dD_exact {m0 δe m2 m3 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429) (hδ : 0.001119 ≤ δe ∧ δe ≤ 0.001121)
    (h3 : m3 = 1e6 * scaleE m0 δe * (1 + √2)) (h2 : m2 = 1e6 * scaleE m0 δe * (√2 - 1)) :
    (2.511e-3 ≤ m3 ^ 2 ∧ m3 ^ 2 ≤ 2.559e-3) ∧ (2.494e-3 ≤ m3 ^ 2 ∧ m3 ^ 2 ≤ 2.534e-3) ∧
      (7.30e-5 ≤ m2 ^ 2 ∧ m2 ^ 2 ≤ 7.68e-5) ∧ m2 + m3 < 0.0642 := by
  obtain ⟨l, u⟩ := scaleE_bounds hm hδ
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have hp3 : 0.050300 ≤ m3 := by rw [h3]; nlinarith
  have hq3 : m3 ≤ 0.050330 := by rw [h3]; nlinarith
  have hp2 : 0.008629 ≤ m2 := by rw [h2]; nlinarith
  have hq2 : m2 ≤ 0.008635 := by rw [h2]; nlinarith
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, by linarith⟩

end YMEP.Nu
