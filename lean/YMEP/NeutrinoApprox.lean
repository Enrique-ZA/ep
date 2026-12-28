import YMEP.NeutrinoSeesaw
import YMEP.NeutrinoScale

/-! Exact scalar seesaw mass versus the zero-energy Schur approximation.
The existing light_spectrum theorem is exact for the effective matrix, not
for the full coupled mass matrix. These bounds quantify that distinction. -/
set_option maxHeartbeats 1000000

namespace YMEP.Nu

noncomputable def exactLightMass (c M : ℝ) : ℝ := -lightEig 0 c M

/-- The Schur mass overestimates the exact light mass by at most c⁴/M³. -/
theorem seesaw_absolute_error {c M : ℝ} (hM : 0 < M) :
    0 ≤ c ^ 2 / M - exactLightMass c M ∧
    c ^ 2 / M - exactLightMass c M ≤ c ^ 4 / M ^ 3 := by
  obtain ⟨hl, hu⟩ := seesaw_bounds (c := c) hM
  have hden : 0 < M + c ^ 2 / M := by positivity
  constructor
  · unfold exactLightMass; linarith
  · have hfrac : c ^ 2 / M - c ^ 2 / (M + c ^ 2 / M) ≤ c ^ 4 / M ^ 3 := by
      apply (le_div_iff₀ (pow_pos hM 3)).2
      field_simp
      nlinarith [sq_nonneg (c ^ 3)]
    unfold exactLightMass
    linarith

/-- Relative error is at most (c/M)². -/
theorem seesaw_relative_error {c M : ℝ} (hM : 0 < M) (hc : c ≠ 0) :
    0 ≤ (c ^ 2 / M - exactLightMass c M) / (c ^ 2 / M) ∧
    (c ^ 2 / M - exactLightMass c M) / (c ^ 2 / M) ≤ (c / M) ^ 2 := by
  obtain ⟨h0, h1⟩ := seesaw_absolute_error (c := c) hM
  have hp : 0 < c ^ 2 / M := div_pos (sq_pos_of_ne_zero hc) hM
  constructor
  · exact div_nonneg h0 (le_of_lt hp)
  · apply (div_le_iff₀ hp).2
    convert h1 using 1; field_simp

/-- Conservative bound for the worst (smallest-gap) Pell channel.
The electron correction need only be nonnegative. -/
theorem pell_expansion_bound {δ : ℝ} (hδ : 0 ≤ δ) :
    (YMEP.AlphaParams.alpha * (1 + Real.sqrt 2) /
      (2 * Real.pi * 33 * (1 + δ))) ^ 2 < 8e-9 := by
  obtain ⟨ha0, ha1⟩ := YMEP.AlphaParams.alpha_bounds
  have hp := Real.pi_gt_d4
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : Real.sqrt 2 < 1.415 := by nlinarith
  have hden : 0 < 2 * Real.pi * 33 * (1 + δ) := by positivity
  have hn : 0 ≤ YMEP.AlphaParams.alpha * (1 + Real.sqrt 2) := by positivity
  have hn1 : YMEP.AlphaParams.alpha * (1 + Real.sqrt 2) < 0.0073 * 2.415 := by
    nlinarith
  have hd1 : 2 * Real.pi * 33 * (1 + δ) > 2 * 3.1415 * 33 := by
    nlinarith [mul_nonneg (le_of_lt Real.pi_pos) hδ]
  have hr0 : 0 ≤ YMEP.AlphaParams.alpha * (1 + Real.sqrt 2) /
      (2 * Real.pi * 33 * (1 + δ)) := div_nonneg hn hden.le
  have hr1 : YMEP.AlphaParams.alpha * (1 + Real.sqrt 2) /
      (2 * Real.pi * 33 * (1 + δ)) < 0.000086 := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  nlinarith

/-- The certified Schur mass intervals leave enough margin for the exact
seesaw correction, simultaneously in both NuFIT 6.0 atmospheric variants. -/
theorem corrected_splittings_one_sigma {m0 δ m2 m3 x2 x3 : ℝ}
    (hm : 0.510425 < m0 ∧ m0 < 0.510429)
    (hδ : 0.001119 ≤ δ ∧ δ ≤ 0.001121)
    (h2 : m2 = 1e6 * scaleE m0 δ * (Real.sqrt 2 - 1))
    (h3 : m3 = 1e6 * scaleE m0 δ * (1 + Real.sqrt 2))
    (hx2 : (1 - 8e-9) * m2 ≤ x2 ∧ x2 ≤ m2)
    (hx3 : (1 - 8e-9) * m3 ≤ x3 ∧ x3 ≤ m3) :
    (2.511e-3 < x3 ^ 2 ∧ x3 ^ 2 < 2.559e-3) ∧
    (2.494e-3 < x3 ^ 2 ∧ x3 ^ 2 < 2.534e-3) ∧
    (7.30e-5 < x2 ^ 2 ∧ x2 ^ 2 < 7.68e-5) ∧ x2 + x3 < 0.0642 := by
  obtain ⟨l, u⟩ := scaleE_bounds hm hδ
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have hp3 : 0.050300 ≤ m3 := by rw [h3]; nlinarith
  have hq3 : m3 ≤ 0.050330 := by rw [h3]; nlinarith
  have hp2 : 0.008629 ≤ m2 := by rw [h2]; nlinarith
  have hq2 : m2 ≤ 0.008635 := by rw [h2]; nlinarith
  have hb3 : 0.050299 < x3 ∧ x3 ≤ 0.050330 := by constructor <;> linarith [hx3.1, hx3.2]
  have hb2 : 0.0086289 < x2 ∧ x2 ≤ 0.008635 := by constructor <;> linarith [hx2.1, hx2.2]
  refine ⟨⟨by nlinarith [hb3.1], by nlinarith [hb3.1, hb3.2]⟩,
    ⟨by nlinarith [hb3.1], by nlinarith [hb3.1, hb3.2]⟩,
    ⟨by nlinarith [hb2.1], by nlinarith [hb2.1, hb2.2]⟩, by linarith [hb2.2, hb3.2]⟩

end YMEP.Nu
