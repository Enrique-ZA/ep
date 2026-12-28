import YMEP.StrandEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Nonlinear boundary reduction of the actual pinned strand density

RSSET sources:
* Mussardo–Riva–Sotkov (2004), section 3, equations (3.7)–(3.8),
  https://arxiv.org/html/hep-th/0406246 : the half-line limiting profile and
  its classical boundary energy.
* Monaco–Mygind–Koshelets (2012), equations (17)–(22),
  https://doi.org/10.1103/PhysRevB.85.094514 : fractional-fluxon boundary
  profiles and the nonlinear derivative/trace relation.

Only the arctangent/exponential profile, square completion and boundary
response are transported. The stiffness g and cosine potential are EP's
existing StrandEnergy.density. This is an exact half-line problem, not the
finite-junction superposition approximation of the Josephson source.
-/

namespace YMEP.NonlinearBoundary

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def boundaryAction (g a : ℝ) : ℝ := 4 * sqrt g * (1 - cos (a / 2))
noncomputable def response (g a : ℝ) : ℝ := 2 * sqrt g * sin (a / 2)
noncomputable def energy (g : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, YMEP.StrandEnergy.density g (u x) (v x)

theorem boundaryAction_hasDeriv (g a : ℝ) :
    HasDerivAt (boundaryAction g) (response g a) a := by
  unfold boundaryAction
  exact ((((hasDerivAt_id a).div_const 2).cos.const_sub 1).const_mul (4 * sqrt g)).congr_deriv
    (by dsimp [response]; ring)

theorem boundaryAction_nonneg (g a : ℝ) : 0 ≤ boundaryAction g a := by
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))

theorem density_nonneg {g : ℝ} (hg : 0 ≤ g) (a v : ℝ) :
    0 ≤ YMEP.StrandEnergy.density g a v := by
  unfold YMEP.StrandEnergy.density
  have h := cos_le_one a
  have hn := mul_nonneg (div_nonneg hg (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg v)
  linarith

/-- Fixed trace, finite action and the vacuum at infinity. All regularity is
explicit, and no equality or saturation is placed in the admissibility data. -/
structure Admissible (g a : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  hasDeriv : ∀ x, HasDerivAt u (v x) x
  slope_continuous : Continuous v
  boundary : u 0 = a
  finite_energy : IntegrableOn (fun x => YMEP.StrandEnergy.density g (u x) (v x)) (Ioi 0)
  vacuum : Tendsto u atTop (𝓝 0)

/-- The entire nonlinear action equals its boundary action plus a nonnegative
square integral. The cosine substrate has not been removed or linearized. -/
theorem energy_excess {g a : ℝ} (hg : 0 ≤ g) (f : Admissible g a) :
    energy g f.u f.v = boundaryAction g a +
      ∫ x in Ioi 0, (sqrt g * f.v x + 2 * sin (f.u x / 2)) ^ 2 / 2 := by
  have hu : Continuous f.u := continuous_iff_continuousAt.mpr fun x => (f.hasDeriv x).continuousAt
  have hc : Continuous (fun x => YMEP.StrandEnergy.calibration g (f.u x) (f.v x)) := by
    unfold YMEP.StrandEnergy.calibration
    exact ((continuous_const.mul f.slope_continuous).mul (Real.continuous_sin.comp (hu.div_const 2)))
  have hint : IntegrableOn (fun x => YMEP.StrandEnergy.calibration g (f.u x) (f.v x)) (Ioi 0) := by
    apply f.finite_energy.mono' hc.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs] using YMEP.StrandEnergy.density_bound hg (f.u x) (f.v x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y => boundaryAction g (f.u y))
      (YMEP.StrandEnergy.calibration g (f.u x) (f.v x)) x := by
    intro x _
    exact ((boundaryAction_hasDeriv g (f.u x)).comp x (f.hasDeriv x)).congr_deriv
      (by dsimp [response, YMEP.StrandEnergy.calibration]; ring)
  have hzero : Tendsto (fun x => boundaryAction g (f.u x)) atTop (𝓝 0) := by
    have ht := ((by unfold boundaryAction; fun_prop : Continuous (boundaryAction g)).tendsto 0).comp f.vacuum
    have h00 : boundaryAction g 0 = 0 := by simp [boundaryAction]
    rw [h00] at ht
    exact ht
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hzero
  rw [f.boundary] at hFTC
  have he : ∀ x, (sqrt g * f.v x + 2 * sin (f.u x / 2)) ^ 2 / 2 =
      YMEP.StrandEnergy.density g (f.u x) (f.v x) +
      YMEP.StrandEnergy.calibration g (f.u x) (f.v x) := by
    intro x
    linarith [YMEP.StrandEnergy.completion_minus hg (f.u x) (f.v x)]
  simp_rw [he]
  rw [integral_add f.finite_energy hint]
  unfold energy
  linarith

theorem energy_lower_bound {g a : ℝ} (hg : 0 ≤ g) (f : Admissible g a) :
    boundaryAction g a ≤ energy g f.u f.v := by
  rw [energy_excess hg f]
  exact le_add_of_nonneg_right (integral_nonneg fun x => by positivity)

noncomputable def seed (g A x : ℝ) : ℝ := A * exp ((-1 / sqrt g) * x)
noncomputable def profile (g A x : ℝ) : ℝ := 4 * arctan (seed g A x)
noncomputable def slope (g A x : ℝ) : ℝ :=
  -4 * seed g A x / (sqrt g * (1 + (seed g A x) ^ 2))

theorem profile_boundary (g A : ℝ) : profile g A 0 = 4 * arctan A := by
  simp [profile, seed]

theorem profile_hasDeriv {g : ℝ} (hg : 0 < g) (A x : ℝ) :
    HasDerivAt (profile g A) (slope g A x) x := by
  have hi := ((((hasDerivAt_id x).const_mul (-1 / sqrt g)).exp).const_mul A).arctan.const_mul 4
  unfold profile seed
  exact hi.congr_deriv (by dsimp [seed, slope]; field_simp)

theorem seed_continuous (g A : ℝ) : Continuous (seed g A) := by unfold seed; fun_prop

theorem profile_continuous (g A : ℝ) : Continuous (profile g A) :=
  (Real.continuous_arctan.comp (seed_continuous g A)).const_mul 4

theorem slope_continuous {g : ℝ} (hg : 0 < g) (A : ℝ) : Continuous (slope g A) := by
  unfold slope
  apply ((seed_continuous g A).const_mul (-4)).div
    ((continuous_const.add ((seed_continuous g A).pow 2)).const_mul (sqrt g))
  intro x
  exact mul_ne_zero (sqrt_pos.mpr hg).ne' (ne_of_gt (by positivity : 0 < 1 + (seed g A x) ^ 2))

theorem sin_half_profile (g A x : ℝ) :
    sin (profile g A x / 2) = 2 * seed g A x / (1 + (seed g A x) ^ 2) := by
  have he : profile g A x / 2 = 2 * arctan (seed g A x) := by unfold profile; ring
  rw [he, sin_two_mul, sin_arctan, cos_arctan]
  have hs : sqrt (1 + (seed g A x) ^ 2) ^ 2 = 1 + (seed g A x) ^ 2 := sq_sqrt (by positivity)
  field_simp
  rw [hs]

theorem cos_half_profile (g A x : ℝ) :
    cos (profile g A x / 2) = (1 - (seed g A x) ^ 2) / (1 + (seed g A x) ^ 2) := by
  have he : profile g A x / 2 = 2 * arctan (seed g A x) := by unfold profile; ring
  rw [he, cos_two_mul, cos_sq_arctan]
  field_simp
; ring

theorem profile_bps {g : ℝ} (hg : 0 < g) (A x : ℝ) :
    sqrt g * slope g A x + 2 * sin (profile g A x / 2) = 0 := by
  rw [sin_half_profile]
  unfold slope
  have hne : sqrt g ≠ 0 := by positivity
  field_simp
; ring

theorem profile_density {g : ℝ} (hg : 0 < g) (A x : ℝ) :
    YMEP.StrandEnergy.density g (profile g A x) (slope g A x) =
      16 * (seed g A x) ^ 2 / (1 + (seed g A x) ^ 2) ^ 2 := by
  have h := YMEP.StrandEnergy.density_quadratic hg.le (profile g A x) (slope g A x)
  have hb := profile_bps hg A x
  rw [sin_half_profile] at h hb
  rw [h]
  have he : sqrt g * slope g A x = -(2 * (2 * seed g A x / (1 + (seed g A x) ^ 2))) := by linarith
  rw [he]
  field_simp
; ring

theorem seed_sq (g A x : ℝ) :
    (seed g A x) ^ 2 = A ^ 2 * exp ((-2 / sqrt g) * x) := by
  unfold seed
  rw [mul_pow, ← exp_nat_mul]
  congr 2
  ring

theorem profile_density_bound {g : ℝ} (hg : 0 < g) (A x : ℝ) :
    YMEP.StrandEnergy.density g (profile g A x) (slope g A x) ≤
      (16 * A ^ 2) * exp ((-2 / sqrt g) * x) := by
  rw [profile_density hg]
  have hd : 0 < (1 + (seed g A x) ^ 2) ^ 2 := by positivity
  have he : 16 * (seed g A x) ^ 2 / (1 + (seed g A x) ^ 2) ^ 2 ≤
      16 * (seed g A x) ^ 2 := by
    apply (div_le_iff₀ hd).mpr
    have hx : 1 ≤ (1 + (seed g A x) ^ 2) ^ 2 := by nlinarith [sq_nonneg (seed g A x)]
    have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 16 * (seed g A x) ^ 2)
    simpa using hh
  calc _ ≤ 16 * (seed g A x) ^ 2 := he
    _ = _ := by rw [seed_sq]; ring

theorem profile_finite_energy {g : ℝ} (hg : 0 < g) (A : ℝ) :
    IntegrableOn (fun x => YMEP.StrandEnergy.density g (profile g A x) (slope g A x)) (Ioi 0) := by
  have hneg : -2 / sqrt g < 0 := div_neg_of_neg_of_pos (by norm_num) (sqrt_pos.mpr hg)
  have hint := (integrableOn_exp_mul_Ioi hneg 0).const_mul (16 * A ^ 2)
  apply hint.mono'
  · have hc : Continuous (fun x => YMEP.StrandEnergy.density g (profile g A x) (slope g A x)) := by
      unfold YMEP.StrandEnergy.density
      exact (((slope_continuous hg A).pow 2).const_mul (g / 2)).add
        (continuous_const.sub (Real.continuous_cos.comp (profile_continuous g A)))
    exact hc.aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg hg.le _ _)]
    exact profile_density_bound hg A x

theorem profile_vacuum {g : ℝ} (hg : 0 < g) (A : ℝ) :
    Tendsto (profile g A) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (-1 / sqrt g) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by norm_num) (sqrt_pos.mpr hg) : -1 / sqrt g < 0)
  have hs : Tendsto (seed g A) atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => A * exp ((-1 / sqrt g) * x)) atTop (𝓝 0)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul A
  have hp := ((Real.continuous_arctan.tendsto 0).comp hs).const_mul 4
  change Tendsto (fun x : ℝ => 4 * arctan (seed g A x)) atTop (𝓝 0)
  simpa only [Function.comp_def, arctan_zero, mul_zero] using hp

noncomputable def minimizer {g : ℝ} (hg : 0 < g) (A : ℝ) : Admissible g (4 * arctan A) where
  u := profile g A
  v := slope g A
  hasDeriv := profile_hasDeriv hg A
  slope_continuous := slope_continuous hg A
  boundary := profile_boundary g A
  finite_energy := profile_finite_energy hg A
  vacuum := profile_vacuum hg A

/-- Eliminating the nonlinear bulk gives the attained boundary energy. -/
theorem minimum_energy {g : ℝ} (hg : 0 < g) (A : ℝ) :
    energy g (profile g A) (slope g A) = boundaryAction g (4 * arctan A) := by
  have h := energy_excess hg.le (minimizer hg A)
  simpa only [minimizer, profile_bps hg, zero_pow (by decide : 2 ≠ 0), zero_div,
    integral_zero, add_zero] using h

theorem attained_minimum {g : ℝ} (hg : 0 < g) (A : ℝ) :
    ∃ f : Admissible g (4 * arctan A), energy g f.u f.v = boundaryAction g (4 * arctan A) ∧
      ∀ h : Admissible g (4 * arctan A), energy g f.u f.v ≤ energy g h.u h.v := by
  refine ⟨minimizer hg A, minimum_energy hg A, ?_⟩
  intro h
  rw [show energy g (minimizer hg A).u (minimizer hg A).v = boundaryAction g (4 * arctan A)
    from minimum_energy hg A]
  exact energy_lower_bound hg.le h

/-- The outward momentum is the derivative of the reduced action. -/
theorem boundary_response {g : ℝ} (hg : 0 < g) (A : ℝ) :
    -g * slope g A 0 = response g (4 * arctan A) := by
  have hb := profile_bps hg A 0
  rw [profile_boundary] at hb
  unfold response
  have hs := sq_sqrt hg.le
  linear_combination -sqrt g * hb + slope g A 0 * hs

theorem boundaryAction_rational (g A : ℝ) :
    boundaryAction g (4 * arctan A) = 8 * sqrt g * A ^ 2 / (1 + A ^ 2) := by
  have hc := cos_half_profile g A 0
  rw [profile_boundary] at hc
  simp only [seed, mul_zero, exp_zero, mul_one] at hc
  unfold boundaryAction
  rw [hc]
  field_simp
; ring

/-- The unit-kink normalization from the same bulk action leaves a nonlinear
fractional trace cost, independent of g. -/
theorem normalized_boundaryAction {g : ℝ} (hg : 0 < g) (a : ℝ) :
    boundaryAction g a / (8 * sqrt g) = (1 - cos (a / 2)) / 2 := by
  unfold boundaryAction
  have hs : sqrt g ≠ 0 := by positivity
  field_simp
; ring

/-- Every trace in the principal interval is covered by the explicit family;
the parameterization does not assume existence of a minimizing state. -/
theorem principal_trace (a : ℝ) (ha : |a| < 2 * π) :
    4 * arctan (tan (a / 4)) = a := by
  have hab := abs_lt.mp ha
  rw [arctan_tan (by linarith : -(π / 2) < a / 4) (by linarith : a / 4 < π / 2)]
  ring

theorem attained_minimum_for_trace {g : ℝ} (hg : 0 < g) (a : ℝ) (ha : |a| < 2 * π) :
    ∃ f : Admissible g a, energy g f.u f.v = boundaryAction g a ∧
      ∀ h : Admissible g a, energy g f.u f.v ≤ energy g h.u h.v := by
  have ht := attained_minimum hg (tan (a / 4))
  rw [principal_trace a ha] at ht
  exact ht

/-- The full nonlinear trace action gives the correct fractional energy law
when the boundary angle itself is 2πq. -/
theorem fractional_trace_cost {g : ℝ} (hg : 0 < g) (q : ℝ) :
    boundaryAction g (2 * π * q) / (8 * sqrt g) = (1 - cos (π * q)) / 2 := by
  rw [normalized_boundaryAction hg]
  congr 3
  ring

/-- The first variation is a flux. Its derivative is the linear impedance
needed in a Cayley scattering transform; the two quantities are distinct. -/
theorem response_hasDeriv (g a : ℝ) :
    HasDerivAt (response g) (sqrt g * cos (a / 2)) a := by
  unfold response
  exact ((((hasDerivAt_id a).div_const 2).sin).const_mul (2 * sqrt g)).congr_deriv
    (by simp only [id_eq]; ring)

theorem vacuum_response (g : ℝ) : sqrt g * cos ((0 : ℝ) / 2) = sqrt g := by simp

theorem fractional_trace_bound {g : ℝ} (hg : 0 < g) (a : ℝ) :
    0 ≤ boundaryAction g a / (8 * sqrt g) ∧ boundaryAction g a / (8 * sqrt g) ≤ 1 := by
  rw [normalized_boundaryAction hg]
  constructor <;> linarith [neg_one_le_cos (a / 2), cos_le_one (a / 2)]

/-- The finite-cutoff action is explicit; no unquantified discarded tail. -/
theorem truncated_profile_energy {g : ℝ} (hg : 0 < g) (A T : ℝ) :
    (∫ x in (0 : ℝ)..T, YMEP.StrandEnergy.density g (profile g A x) (slope g A x)) =
      boundaryAction g (4 * arctan A) - boundaryAction g (profile g A T) := by
  have hderiv : ∀ x, HasDerivAt (fun y => -boundaryAction g (profile g A y))
      (YMEP.StrandEnergy.density g (profile g A x) (slope g A x)) x := by
    intro x
    have hb := profile_bps hg A x
    have hc := YMEP.StrandEnergy.completion_minus hg.le (profile g A x) (slope g A x)
    rw [hb] at hc
    have he : - (response g (profile g A x) * slope g A x) =
        YMEP.StrandEnergy.density g (profile g A x) (slope g A x) := by
      dsimp [response, YMEP.StrandEnergy.calibration] at hc ⊢
      nlinarith
    exact (((boundaryAction_hasDeriv g (profile g A x)).comp x (profile_hasDeriv hg A x)).neg).congr_deriv he
  have hi : Continuous (fun x => YMEP.StrandEnergy.density g (profile g A x) (slope g A x)) := by
    unfold YMEP.StrandEnergy.density
    exact (((slope_continuous hg A).pow 2).const_mul (g / 2)).add
      (continuous_const.sub (Real.continuous_cos.comp (profile_continuous g A)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hi.intervalIntegrable 0 T)
  rw [profile_boundary] at h
  linarith

theorem tail_action_rational (g A T : ℝ) :
    boundaryAction g (profile g A T) =
      8 * sqrt g * (seed g A T) ^ 2 / (1 + (seed g A T) ^ 2) := by
  unfold profile
  exact boundaryAction_rational g (seed g A T)

theorem tail_action_bound (g A T : ℝ) :
    boundaryAction g (profile g A T) ≤
      (8 * sqrt g * A ^ 2) * exp ((-2 / sqrt g) * T) := by
  rw [tail_action_rational]
  have hd : 0 < 1 + (seed g A T) ^ 2 := by positivity
  calc
    _ ≤ 8 * sqrt g * (seed g A T) ^ 2 := by
      apply (div_le_iff₀ hd).mpr
      have hn : 0 ≤ 8 * sqrt g * (seed g A T) ^ 2 := by positivity
      nlinarith [mul_nonneg hn (sq_nonneg (seed g A T))]
    _ = _ := by rw [seed_sq]; ring

theorem one_third_trace_cost {g : ℝ} (hg : 0 < g) :
    boundaryAction g (2 * π / 3) / (8 * sqrt g) = 1 / 4 := by
  rw [normalized_boundaryAction hg]
  have he : (2 * π / 3) / 2 = π / 3 := by ring
  rw [he, cos_pi_div_three]
  norm_num

end YMEP.NonlinearBoundary
