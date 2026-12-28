import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YMEP.AlphaParams

/-!
# YMEP.Birefringence — numerical value of the pre-registered cosmic-birefringence angle

Prediction form used in `Pre-Draft-v2.md`: `β = α/2` (radians), with `α = 1/137.035999084`; the Pre-Draft note
quoted the number `0.209°` (the formula as first written in the note was corrected by the author; the exact form is to be
confirmed by the author).
* `(α/2)` radians in degrees is `0.2090…` (`beta_half_alpha_deg_bounds`);
* `α` radians in degrees is `0.4181…` (`beta_alpha_deg_bounds`);
* `1/α = 137.035999084` (`inv_alpha_value`).

`zscore pred obs σ = (obs − pred)/σ`; `zscore_ACT_example` evaluates it for `β = 0.215 ± 0.074` degrees, the value
reported in the ACT DR6 abstract (arXiv:2509.13654); `zscore_Eskilt`, `zscore_Lonappan` for the two later values.
-/

namespace YMEP.Birefringence

open Real YMEP.AlphaParams

/-- radians → degrees. -/
noncomputable def toDeg (x : ℝ) : ℝ := x * (180 / π)

theorem beta_half_alpha_deg_bounds : 0.2090 < toDeg (alpha / 2) ∧ toDeg (alpha / 2) < 0.2092 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  unfold toDeg
  constructor
  · rw [show alpha / 2 * (180 / π) = alpha * 90 / π by ring, lt_div_iff₀ pi_pos]; nlinarith
  · rw [show alpha / 2 * (180 / π) = alpha * 90 / π by ring, div_lt_iff₀ pi_pos]; nlinarith

theorem beta_alpha_deg_bounds : 0.4180 < toDeg alpha ∧ toDeg alpha < 0.4184 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  unfold toDeg
  constructor
  · rw [show alpha * (180 / π) = alpha * 180 / π by ring, lt_div_iff₀ pi_pos]; nlinarith
  · rw [show alpha * (180 / π) = alpha * 180 / π by ring, div_lt_iff₀ pi_pos]; nlinarith

theorem inv_alpha_value : 1 / alpha = 137.035999084 := by
  unfold alpha; norm_num

/-- `z = (obs − pred)/σ`. -/
noncomputable def zscore (pred obs σ : ℝ) : ℝ := (obs - pred) / σ

/-- ACT DR6 value as quoted in secondary summaries: `β = 0.215 ± 0.074°`; prediction `(α/2)` in degrees. -/
theorem zscore_ACT_example : 0.05 < zscore (toDeg (alpha / 2)) 0.215 0.074 ∧
    zscore (toDeg (alpha / 2)) 0.215 0.074 < 0.09 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  unfold zscore
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Eskilt (arXiv:2608.06480, Aug 2026), joint ACT + Planck, instrumental priors at face value: `β = 0.277 ± 0.057`. -/
theorem zscore_Eskilt : 1.1 < zscore (toDeg (alpha / 2)) 0.277 0.057 ∧
    zscore (toDeg (alpha / 2)) 0.277 0.057 < 1.3 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  unfold zscore
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Lonappan et al. (ApJL 2026), eight Planck maps anchored to the Minami–Komatsu calibration: `β = 0.37 ± 0.12`. -/
theorem zscore_Lonappan : 1.2 < zscore (toDeg (alpha / 2)) 0.37 0.12 ∧
    zscore (toDeg (alpha / 2)) 0.37 0.12 < 1.5 := by
  obtain ⟨h1, h2⟩ := beta_half_alpha_deg_bounds
  unfold zscore
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end YMEP.Birefringence
