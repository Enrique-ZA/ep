import YMEP.FKBridge

/-!
# Energy calibration for the strand action already used in EP §6.1

RSSET structure retrieved from the Bogomolny completion for sine-Gordon;
source comparison: https://arxiv.org/abs/2311.17805 (ordinary versus modified
multi-kinks), and the existing source trail in FKBridge.lean.
Only square completion, the periodic potential, orientation and boundary
primitive are transported. The target density is exactly EP's existing one.
This does not identify a linking quadratic form with this nonlinear action.
-/

namespace YMEP.StrandEnergy

open Real

noncomputable def density (g φ v : ℝ) : ℝ := g / 2 * v ^ 2 + (1 - cos φ)
noncomputable def calibration (g φ v : ℝ) : ℝ := 2 * sqrt g * v * sin (φ / 2)

theorem potential_half_angle (φ : ℝ) : 1 - cos φ = 2 * sin (φ / 2) ^ 2 := by
  have h := Real.cos_sq (φ / 2)
  have he : 2 * (φ / 2) = φ := by ring
  rw [he] at h
  nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]

theorem density_quadratic {g : ℝ} (hg : 0 ≤ g) (φ v : ℝ) :
    density g φ v = ((sqrt g * v) ^ 2 + (2 * sin (φ / 2)) ^ 2) / 2 := by
  have hgv : (sqrt g * v) ^ 2 = g * v ^ 2 := by rw [mul_pow, sq_sqrt hg]
  unfold density
  rw [potential_half_angle]
  nlinarith

/-- Exact energy decomposition, not a lower-bound hypothesis. -/
theorem completion_plus {g : ℝ} (hg : 0 ≤ g) (φ v : ℝ) :
    density g φ v = (sqrt g * v - 2 * sin (φ / 2)) ^ 2 / 2 + calibration g φ v := by
  rw [density_quadratic hg]
  unfold calibration
  ring

theorem completion_minus {g : ℝ} (hg : 0 ≤ g) (φ v : ℝ) :
    density g φ v = (sqrt g * v + 2 * sin (φ / 2)) ^ 2 / 2 - calibration g φ v := by
  rw [density_quadratic hg]
  unfold calibration
  ring

theorem density_bound {g : ℝ} (hg : 0 ≤ g) (φ v : ℝ) :
    |calibration g φ v| ≤ density g φ v := by
  have hp := completion_plus hg φ v
  have hm := completion_minus hg φ v
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (sqrt g * v - 2 * sin (φ / 2)),
    sq_nonneg (sqrt g * v + 2 * sin (φ / 2))]

/-- Saturation is precisely a first-order differential condition on the profile. -/
theorem saturation_plus_iff {g : ℝ} (hg : 0 ≤ g) (φ v : ℝ) :
    density g φ v = calibration g φ v ↔ sqrt g * v = 2 * sin (φ / 2) := by
  rw [completion_plus hg]
  constructor
  · intro h
    have hs : (sqrt g * v - 2 * sin (φ / 2)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    rw [h]
    ring

/-- The calibration density is an exact derivative along any differentiable profile. -/
theorem calibration_primitive {φ : ℝ → ℝ} {v x g : ℝ} (hφ : HasDerivAt φ v x) :
    HasDerivAt (fun y => -4 * sqrt g * cos (φ y / 2))
      (calibration g (φ x) v) x := by
  convert (((hφ.div_const 2).cos).const_mul (-4 * sqrt g)) using 1; 
    dsimp [calibration]; ring

/-- The known unit-winding kink is an explicit saturating profile for this density. -/
theorem kink_saturates {g : ℝ} (hg : 0 < g) (x : ℝ) :
    density g (YMEP.FK.kink (x / sqrt g))
      (2 * YMEP.FK.sech (x / sqrt g) / sqrt g) =
    calibration g (YMEP.FK.kink (x / sqrt g))
      (2 * YMEP.FK.sech (x / sqrt g) / sqrt g) := by
  apply (saturation_plus_iff hg.le _ _).mpr
  rw [YMEP.FK.sin_half_kink]
  have hn : sqrt g ≠ 0 := by positivity
  field_simp

/-- The density evaluated on that profile is the previously integrated FK energy. -/
theorem kink_density_eq {g : ℝ} (x : ℝ) :
    density g (YMEP.FK.kink (x / sqrt g))
      (2 * YMEP.FK.sech (x / sqrt g) / sqrt g) = YMEP.FK.dens g x := by
  rfl

end YMEP.StrandEnergy
