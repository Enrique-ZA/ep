import YMEP.NonlinearBoundary

/-!
# Global nonlinear minimum and the constant-gradient action

RSSET sources: the Bogomolny structure and profiles already sourced in
StrandEnergy/FKBridge; Blanco-Pillado et al., arXiv:2411.13521v2,
https://arxiv.org/html/2411.13521v2 , eqs. (3.7)–(3.8), (4.11)–(4.12).
Cargo: the square-root area factor for a constant gradient. The potential
and stiffness are the local strand density. The proof is a minimization of
that nonlinear density, not an equality premise for the minimized energy.
The constant-gradient class is explicit; no curved-worldsheet statement
is inferred from it.
-/

namespace YMEP.KinkVariational

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def energy (g : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x, YMEP.StrandEnergy.density g (u x) (v x)

structure UnitWall (g : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  hasDeriv : ∀ x, HasDerivAt u (v x) x
  slope_continuous : Continuous v
  finite_energy : Integrable (fun x => YMEP.StrandEnergy.density g (u x) (v x))
  left_vacuum : Tendsto u atBot (𝓝 0)
  right_vacuum : Tendsto u atTop (𝓝 (2 * π))

/-- The full action, with the original cosine potential, has a nonnegative
excess above the topological unit-wall cost. -/
theorem energy_excess {g : ℝ} (hg : 0 ≤ g) (f : UnitWall g) :
    energy g f.u f.v = 8 * sqrt g +
      ∫ x, (sqrt g * f.v x - 2 * sin (f.u x / 2)) ^ 2 / 2 := by
  have hu : Continuous f.u := continuous_iff_continuousAt.mpr fun x => (f.hasDeriv x).continuousAt
  have hc : Continuous (fun x => YMEP.StrandEnergy.calibration g (f.u x) (f.v x)) := by
    unfold YMEP.StrandEnergy.calibration
    exact ((continuous_const.mul f.slope_continuous).mul (Real.continuous_sin.comp (hu.div_const 2)))
  have hi : Integrable (fun x => YMEP.StrandEnergy.calibration g (f.u x) (f.v x)) := by
    apply f.finite_energy.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using YMEP.StrandEnergy.density_bound hg (f.u x) (f.v x)
  have hd : ∀ x, HasDerivAt (fun y => -4 * sqrt g * cos (f.u y / 2))
      (YMEP.StrandEnergy.calibration g (f.u x) (f.v x)) x :=
    fun x => YMEP.StrandEnergy.calibration_primitive (f.hasDeriv x)
  have hbot : Tendsto (fun y => -4 * sqrt g * cos (f.u y / 2)) atBot (𝓝 (-4 * sqrt g)) := by
    convert ((Real.continuous_cos.tendsto 0).comp (by simpa using f.left_vacuum.div_const 2)).const_mul (-4 * sqrt g) using 1 <;> simp
  have htop : Tendsto (fun y => -4 * sqrt g * cos (f.u y / 2)) atTop (𝓝 (4 * sqrt g)) := by
    have ht := ((Real.continuous_cos.tendsto π).comp (by simpa using f.right_vacuum.div_const 2)).const_mul (-4 * sqrt g)
    simpa using ht
  have hFTC := integral_of_hasDerivAt_of_tendsto hd hi hbot htop
  have he : ∀ x, (sqrt g * f.v x - 2 * sin (f.u x / 2)) ^ 2 / 2 =
      YMEP.StrandEnergy.density g (f.u x) (f.v x) -
      YMEP.StrandEnergy.calibration g (f.u x) (f.v x) := by
    intro x
    linarith [YMEP.StrandEnergy.completion_plus hg (f.u x) (f.v x)]
  simp_rw [he]
  rw [integral_sub f.finite_energy hi]
  unfold energy
  linarith

theorem energy_lower_bound {g : ℝ} (hg : 0 ≤ g) (f : UnitWall g) :
    8 * sqrt g ≤ energy g f.u f.v := by
  rw [energy_excess hg f]
  exact le_add_of_nonneg_right (integral_nonneg fun x => by positivity)

noncomputable def profile (g x : ℝ) : ℝ := YMEP.FK.kink (x / sqrt g)
noncomputable def slope (g x : ℝ) : ℝ := 2 * YMEP.FK.sech (x / sqrt g) / sqrt g

theorem profile_hasDeriv {g : ℝ} (_hg : 0 < g) (x : ℝ) :
    HasDerivAt (profile g) (slope g x) x := by
  have hd := (YMEP.FK.kink_hasDerivAt (x / sqrt g)).comp x ((hasDerivAt_id x).div_const (sqrt g))
  change HasDerivAt (profile g) _ x at hd
  exact hd.congr_deriv (by dsimp [slope]; ring)

theorem profile_finite_energy {g : ℝ} (hg : 0 < g) :
    Integrable (fun x => YMEP.StrandEnergy.density g (profile g x) (slope g x)) := by
  have he : (fun x => YMEP.StrandEnergy.density g (profile g x) (slope g x)) =
      fun x => 4 * YMEP.FK.sech (x / sqrt g) ^ 2 := by
    funext x
    exact YMEP.FK.dens_eq g x hg
  rw [he]
  exact (YMEP.FK.sech_sq_integrable.comp_div (sqrt_pos.mpr hg).ne').const_mul 4

noncomputable def minimizer {g : ℝ} (hg : 0 < g) : UnitWall g where
  u := profile g
  v := slope g
  hasDeriv := profile_hasDeriv hg
  slope_continuous := by
    unfold slope YMEP.FK.sech
    exact (continuous_const.mul (continuous_const.div
      (Real.continuous_cosh.comp (continuous_id.div_const _)) (fun x => (cosh_pos _).ne'))).div_const _
  finite_energy := profile_finite_energy hg
  left_vacuum := by
    exact YMEP.FK.kink_tendsto_bot.comp (tendsto_id.atBot_div_const (sqrt_pos.mpr hg))
  right_vacuum := by
    exact YMEP.FK.kink_tendsto_top.comp (tendsto_id.atTop_div_const (sqrt_pos.mpr hg))

theorem minimum_energy {g : ℝ} (hg : 0 < g) :
    energy g (profile g) (slope g) = 8 * sqrt g := by
  exact YMEP.FK.kink_energy_g g hg

theorem attained_minimum {g : ℝ} (hg : 0 < g) :
    ∃ f : UnitWall g, energy g f.u f.v = 8 * sqrt g ∧
      ∀ h : UnitWall g, energy g f.u f.v ≤ energy g h.u h.v := by
  refine ⟨minimizer hg, minimum_energy hg, ?_⟩
  intro h
  change energy g (profile g) (slope g) ≤ _
  rw [minimum_energy hg]
  exact energy_lower_bound hg.le h

noncomputable def tiltedStiffness (g p : ℝ) : ℝ := g * (1 + p ^ 2)
noncomputable def tiltedCost (g p : ℝ) : ℝ := 8 * sqrt g * sqrt (1 + p ^ 2)

theorem tilted_stiffness_pos {g : ℝ} (hg : 0 < g) (p : ℝ) : 0 < tiltedStiffness g p := by
  unfold tiltedStiffness
  positivity

/-- A constant extra gradient factor changes the original nonlinear
stiffness, including its minimizing profile width. -/
theorem tilted_density (g p u v : ℝ) :
    g / 2 * ((1 + p ^ 2) * v ^ 2) + (1 - cos u) =
      YMEP.StrandEnergy.density (tiltedStiffness g p) u v := by
  dsimp [YMEP.StrandEnergy.density, tiltedStiffness]
  ring

theorem tilted_cost_eq {g : ℝ} (hg : 0 ≤ g) (p : ℝ) :
    8 * sqrt (tiltedStiffness g p) = tiltedCost g p := by
  rw [tiltedStiffness, Real.sqrt_mul hg]
  dsimp [tiltedCost]
  ring

theorem tilted_attained_minimum {g : ℝ} (hg : 0 < g) (p : ℝ) :
    ∃ f : UnitWall (tiltedStiffness g p),
      energy (tiltedStiffness g p) f.u f.v = tiltedCost g p ∧
      ∀ h : UnitWall (tiltedStiffness g p),
        energy (tiltedStiffness g p) f.u f.v ≤ energy (tiltedStiffness g p) h.u h.v := by
  simpa only [tilted_cost_eq hg.le] using attained_minimum (tilted_stiffness_pos hg p)

/-- Exact rational remainder of the square-root action, before estimation. -/
theorem sqrt_remainder {x : ℝ} (hx : 0 ≤ x) :
    1 + x / 2 - sqrt (1 + x) = x ^ 2 / (2 * (1 + sqrt (1 + x)) ^ 2) := by
  have hs : sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by positivity)
  have hn : 1 + sqrt (1 + x) ≠ 0 := by positivity
  field_simp
  nlinarith [sq_nonneg (sqrt (1 + x)), sq_nonneg x]

theorem sqrt_remainder_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 + x / 2 - sqrt (1 + x) ∧
      1 + x / 2 - sqrt (1 + x) ≤ x ^ 2 / 8 := by
  rw [sqrt_remainder hx]
  have hs : 1 ≤ sqrt (1 + x) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x by linarith)
    simpa using this
  have hd : 8 ≤ 2 * (1 + sqrt (1 + x)) ^ 2 := by nlinarith
  constructor
  · positivity
  · exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) hd

theorem tilted_quadratic_error {g : ℝ} (_hg : 0 ≤ g) (p : ℝ) :
    0 ≤ 8 * sqrt g * (1 + p ^ 2 / 2) - tiltedCost g p ∧
      8 * sqrt g * (1 + p ^ 2 / 2) - tiltedCost g p ≤ sqrt g * p ^ 4 := by
  have h := sqrt_remainder_bounds (sq_nonneg p)
  have hp : 0 ≤ 8 * sqrt g := by positivity
  have h₁ := mul_nonneg hp h.1
  have h₂ := mul_le_mul_of_nonneg_left h.2 hp
  dsimp [tiltedCost]
  constructor <;> nlinarith

end YMEP.KinkVariational
