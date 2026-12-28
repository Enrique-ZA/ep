import YMEP.KinkVariational
import YMEP.LatticeBogomolny
import Mathlib.MeasureTheory.Group.Integral

/-!
# The original nonlinear action controls the centred kink profile

RSSET sources: Estep, A Posteriori Error Bounds and Global Error Control
for Approximation of Ordinary Differential Equations,
https://doi.org/10.1137/0732001 ; Estep–Holst–Mikulencak, Accounting for
Stability: A Posteriori Error Estimates Based on Residuals and Variational
Analysis, https://ccom.ucsd.edu/~mholst/pubs/dist/EHM2001.pdf , section 2.
Cargo: differential residual, Young's inequality and an exponential
integrating factor. The force, stiffness and residual are derived from the
local cosine density and its verified calibration. The profile centre and
finite observation interval are explicit. No noise model or fitted constant
is introduced; this is a deterministic stability bound.
-/

namespace YMEP.KinkResidual

open Real MeasureTheory Set Filter Finset
open scoped Topology

noncomputable def force (u : ℝ) : ℝ := 2 * sin (u / 2)
noncomputable def residual (g u v : ℝ) : ℝ := sqrt g * v - force u
noncomputable def growth (g : ℝ) : ℝ := 3 / sqrt g

/-- The full periodic force is globally Lipschitz; no linearization. -/
theorem force_lipschitz (u w : ℝ) : |force u - force w| ≤ |u - w| := by
  have h := abs_sin_sub_sin_le (u / 2) (w / 2)
  have he : u / 2 - w / 2 = (u - w) / 2 := by ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  unfold force
  have hf : 2 * sin (u / 2) - 2 * sin (w / 2) = 2 * (sin (u / 2) - sin (w / 2)) := by ring
  rw [hf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem residual_sq_bound {g : ℝ} (hg : 0 ≤ g) (u v : ℝ) :
    residual g u v ^ 2 ≤ 4 * YMEP.StrandEnergy.density g u v := by
  have he := YMEP.StrandEnergy.completion_plus hg u v
  have hb := (abs_le.mp (YMEP.StrandEnergy.density_bound hg u v)).1
  change _ = residual g u v ^ 2 / 2 + _ at he
  linarith

theorem wall_residual_integrable {g : ℝ} (hg : 0 ≤ g) (f : YMEP.KinkVariational.UnitWall g) :
    Integrable (fun x => residual g (f.u x) (f.v x) ^ 2) := by
  have hu : Continuous f.u := continuous_iff_continuousAt.mpr fun x => (f.hasDeriv x).continuousAt
  have hc : Continuous (fun x => residual g (f.u x) (f.v x) ^ 2) := by
    unfold residual force
    exact ((continuous_const.mul f.slope_continuous).sub
      ((Real.continuous_sin.comp (hu.div_const 2)).const_mul 2)).pow 2
  apply (f.finite_energy.const_mul 4).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (residual g (f.u x) (f.v x)))] using residual_sq_bound hg (f.u x) (f.v x)

/-- The residual norm is the actual excess of the original full-line action. -/
theorem wall_residual_integral {g : ℝ} (hg : 0 ≤ g) (f : YMEP.KinkVariational.UnitWall g) :
    (∫ x, residual g (f.u x) (f.v x) ^ 2) =
      2 * (YMEP.KinkVariational.energy g f.u f.v - 8 * sqrt g) := by
  have he := YMEP.KinkVariational.energy_excess hg f
  change _ = 8 * sqrt g + ∫ x, residual g (f.u x) (f.v x) ^ 2 / 2 at he
  rw [integral_div] at he
  linarith

/-- The known comparison profile solves the same first-order equation. -/
theorem kink_first_order {g : ℝ} (hg : 0 < g) (x : ℝ) :
    sqrt g * YMEP.KinkVariational.slope g x = force (YMEP.KinkVariational.profile g x) := by
  unfold YMEP.KinkVariational.profile YMEP.KinkVariational.slope force
  rw [YMEP.FK.sin_half_kink]
  have hs : sqrt g ≠ 0 := by positivity
  field_simp

/-- Lipschitz and Young inequalities give the residual-controlled squared
error derivative. The coefficient is executed algebra, not a fitted rate. -/
theorem error_differential_bound {g u w v p : ℝ} (hg : 0 < g)
    (hp : sqrt g * p = force w) :
    2 * (u - w) * (v - p) ≤
      growth g * (u - w) ^ 2 + residual g u v ^ 2 / sqrt g := by
  have hforce : (force u - force w) ^ 2 ≤ (u - w) ^ 2 := by
    exact (sq_le_sq).mpr (force_lipschitz u w)
  have h1 := sq_nonneg ((u - w) - (force u - force w))
  have h2 := sq_nonneg ((u - w) - residual g u v)
  have he : sqrt g * (v - p) = residual g u v + force u - force w := by
    unfold residual
    linarith [hp]
  have hroot : 0 < sqrt g := sqrt_pos.mpr hg
  have hb : sqrt g * (2 * (u - w) * (v - p)) ≤
      3 * (u - w) ^ 2 + residual g u v ^ 2 := by
    have he' := congrArg (fun t : ℝ => 2 * (u - w) * t) he
    nlinarith [he']
  unfold growth
  calc 2 * (u - w) * (v - p) ≤
      (3 * (u - w) ^ 2 + residual g u v ^ 2) / sqrt g :=
        (le_div_iff₀ hroot).mpr (by nlinarith [hb])
       _ = _ := by ring

noncomputable def weightedError (g : ℝ) (u w : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-growth g * x) * (u x - w x) ^ 2
noncomputable def weightedSlope (g : ℝ) (u w v p : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (-growth g * x) *
    (2 * (u x - w x) * (v x - p x) - growth g * (u x - w x) ^ 2)

theorem weightedError_hasDeriv {g x : ℝ} {u w v p : ℝ → ℝ}
    (hu : HasDerivAt u (v x) x) (hw : HasDerivAt w (p x) x) :
    HasDerivAt (weightedError g u w) (weightedSlope g u w v p x) x := by
  have h := (((hasDerivAt_id x).const_mul (-growth g)).exp).fun_mul ((hu.fun_sub hw).pow 2)
  change HasDerivAt (weightedError g u w) _ x at h
  exact h.congr_deriv (by dsimp [weightedSlope]; ring)

/-- Integrating-factor estimate on a finite interval, retaining the initial
profile mismatch and the actual integrated squared residual. -/
theorem finite_profile_bound {g x : ℝ} (hg : 0 < g) (hx : 0 ≤ x)
    (u w v p : ℝ → ℝ)
    (hu : ∀ s, HasDerivAt u (v s) s) (hw : ∀ s, HasDerivAt w (p s) s)
    (hv : Continuous v) (hpcont : Continuous p)
    (hp : ∀ s, sqrt g * p s = force (w s)) :
    (u x - w x) ^ 2 ≤ exp (growth g * x) *
      ((u 0 - w 0) ^ 2 + (∫ s in (0 : ℝ)..x, residual g (u s) (v s) ^ 2) / sqrt g) := by
  have hucont : Continuous u := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
  have hwcont : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hdcont : Continuous (weightedSlope g u w v p) := by unfold weightedSlope; fun_prop
  have hrcont : Continuous (fun s => residual g (u s) (v s) ^ 2 / sqrt g) := by
    unfold residual force
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => weightedError_hasDeriv (hu s) (hw s)) (hdcont.intervalIntegrable 0 x)
  have hle : weightedError g u w x - weightedError g u w 0 ≤
      ∫ s in (0 : ℝ)..x, residual g (u s) (v s) ^ 2 / sqrt g := by
    rw [← hFTC]
    apply intervalIntegral.integral_mono_on hx (hdcont.intervalIntegrable 0 x) (hrcont.intervalIntegrable 0 x)
    intro s hs
    have hb := mul_le_mul_of_nonneg_left (error_differential_bound (u := u s) (v := v s) hg (hp s))
      (exp_pos (-growth g * s)).le
    have he : exp (-growth g * s) ≤ 1 := by
      apply exp_le_one_iff.mpr
      unfold growth
      have hs0 := hs.1
      have hrate : 0 ≤ 3 / sqrt g := by positivity
      nlinarith
    have he' := mul_le_mul_of_nonneg_right he
      (show 0 ≤ residual g (u s) (v s) ^ 2 / sqrt g by positivity)
    unfold weightedSlope
    nlinarith
  rw [intervalIntegral.integral_div] at hle
  have hw0 : weightedError g u w 0 = (u 0 - w 0) ^ 2 := by simp [weightedError]
  rw [hw0] at hle
  have hm := mul_le_mul_of_nonneg_left hle (exp_pos (growth g * x)).le
  have he : exp (growth g * x) * weightedError g u w x = (u x - w x) ^ 2 := by
    unfold weightedError
    rw [← mul_assoc, ← exp_add]
    simp
  nlinarith

/-- For a finite-energy wall, the stability bound uses its original action
excess; an independent small-residual premise is unnecessary. -/
theorem wall_profile_bound {g x : ℝ} (hg : 0 < g) (hx : 0 ≤ x)
    (f : YMEP.KinkVariational.UnitWall g) :
    (f.u x - YMEP.KinkVariational.profile g x) ^ 2 ≤ exp (growth g * x) *
      ((f.u 0 - π) ^ 2 + 2 * (YMEP.KinkVariational.energy g f.u f.v - 8 * sqrt g) / sqrt g) := by
  have hpcont : Continuous (YMEP.KinkVariational.slope g) := by
    unfold YMEP.KinkVariational.slope YMEP.FK.sech
    exact (continuous_const.mul (continuous_const.div
      (Real.continuous_cosh.comp (continuous_id.div_const _))
      (fun x => (cosh_pos _).ne'))).div_const _
  have hb := finite_profile_bound hg hx f.u (YMEP.KinkVariational.profile g)
    f.v (YMEP.KinkVariational.slope g) f.hasDeriv (YMEP.KinkVariational.profile_hasDeriv hg)
    f.slope_continuous hpcont (kink_first_order hg)
  have hi : (∫ s in (0 : ℝ)..x, residual g (f.u s) (f.v s) ^ 2) ≤
      ∫ s, residual g (f.u s) (f.v s) ^ 2 := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_le_integral (wall_residual_integrable hg.le f) (Eventually.of_forall fun s => sq_nonneg _)
  rw [wall_residual_integral hg.le f] at hi
  have hk0 : YMEP.KinkVariational.profile g 0 = π := by
    simp [YMEP.KinkVariational.profile, YMEP.FK.kink, arctan_one]
    ring
  rw [hk0] at hb
  have he := div_le_div_of_nonneg_right hi (sqrt_nonneg g)
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (exp_pos _).le)

theorem reflected_density (g u v : ℝ) :
    YMEP.StrandEnergy.density g (2 * π - u) v = YMEP.StrandEnergy.density g u v := by
  unfold YMEP.StrandEnergy.density
  rw [cos_sub]
  simp

theorem profile_reflection (g x : ℝ) :
    YMEP.KinkVariational.profile g (-x) = 2 * π - YMEP.KinkVariational.profile g x := by
  unfold YMEP.KinkVariational.profile YMEP.FK.kink
  rw [neg_div, exp_neg, arctan_inv_of_pos (exp_pos _)]
  ring

noncomputable def reflectedWall {g : ℝ} (f : YMEP.KinkVariational.UnitWall g) :
    YMEP.KinkVariational.UnitWall g where
  u := fun x => 2 * π - f.u (-x)
  v := fun x => f.v (-x)
  hasDeriv := fun x => by
    convert ((f.hasDeriv (-x)).comp x (hasDerivAt_neg x)).const_sub (2 * π) using 1 <;> first | rfl | ring
  slope_continuous := f.slope_continuous.comp continuous_neg
  finite_energy := by
    simp_rw [reflected_density]
    exact f.finite_energy.comp_neg
  left_vacuum := by
    have h := (tendsto_const_nhds (x := 2 * π)).sub
      (f.right_vacuum.comp tendsto_neg_atBot_atTop)
    simpa using h
  right_vacuum := by
    have h := (tendsto_const_nhds (x := 2 * π)).sub
      (f.left_vacuum.comp tendsto_neg_atTop_atBot)
    simpa using h

theorem reflected_energy {g : ℝ} (f : YMEP.KinkVariational.UnitWall g) :
    YMEP.KinkVariational.energy g (reflectedWall f).u (reflectedWall f).v =
      YMEP.KinkVariational.energy g f.u f.v := by
  unfold YMEP.KinkVariational.energy
  simp only [reflectedWall, reflected_density]
  exact integral_neg_eq_self (fun x : ℝ => YMEP.StrandEnergy.density g (f.u x) (f.v x)) volume

/-- The estimate controls both sides of the wall, without assuming a
reflection symmetry of the approximate configuration. -/
theorem wall_profile_bound_abs {g : ℝ} (hg : 0 < g)
    (f : YMEP.KinkVariational.UnitWall g) (x : ℝ) :
    (f.u x - YMEP.KinkVariational.profile g x) ^ 2 ≤ exp (growth g * |x|) *
      ((f.u 0 - π) ^ 2 + 2 * (YMEP.KinkVariational.energy g f.u f.v - 8 * sqrt g) / sqrt g) := by
  by_cases hx : 0 ≤ x
  · simpa only [abs_of_nonneg hx] using wall_profile_bound hg hx f
  · have hx' : 0 ≤ -x := by linarith
    have hb := wall_profile_bound hg hx' (reflectedWall f)
    rw [reflected_energy, profile_reflection] at hb
    have ha : |x| = -x := abs_of_neg (lt_of_not_ge hx)
    simp only [reflectedWall, neg_neg, neg_zero] at hb
    rw [ha]
    convert hb using 1 <;> ring

theorem compact_profile_bound {g R : ℝ} (hg : 0 < g)
    (f : YMEP.KinkVariational.UnitWall g) {x : ℝ} (hx : |x| ≤ R) :
    (f.u x - YMEP.KinkVariational.profile g x) ^ 2 ≤ exp (growth g * R) *
      ((f.u 0 - π) ^ 2 + 2 * (YMEP.KinkVariational.energy g f.u f.v - 8 * sqrt g) / sqrt g) := by
  have hE := YMEP.KinkVariational.energy_lower_bound hg.le f
  have hrate : 0 ≤ growth g := by unfold growth; positivity
  have hcoef : 0 ≤ (f.u 0 - π) ^ 2 +
      2 * (YMEP.KinkVariational.energy g f.u f.v - 8 * sqrt g) / sqrt g := by positivity
  exact (wall_profile_bound_abs hg f x).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hrate)) hcoef)

/-- Arbitrarily chosen points in any fixed compact interval converge to
the kink when the centre and original action converge. This includes the
uniform-on-compacts test, not only a fixed-point statement. -/
theorem compact_profile_convergence {g R : ℝ} (hg : 0 < g)
    (f : ℕ → YMEP.KinkVariational.UnitWall g) (x : ℕ → ℝ)
    (hx : ∀ j, |x j| ≤ R)
    (hc : Tendsto (fun j => (f j).u 0) atTop (𝓝 π))
    (hE : Tendsto (fun j => YMEP.KinkVariational.energy g (f j).u (f j).v)
      atTop (𝓝 (8 * sqrt g))) :
    Tendsto (fun j => (f j).u (x j) - YMEP.KinkVariational.profile g (x j)) atTop (𝓝 0) := by
  have hm : Tendsto (fun j => exp (growth g * R) *
      (((f j).u 0 - π) ^ 2 + 2 *
        (YMEP.KinkVariational.energy g (f j).u (f j).v - 8 * sqrt g) / sqrt g)) atTop (𝓝 0) := by
    convert (((hc.sub tendsto_const_nhds).pow 2).add
      (((hE.sub tendsto_const_nhds).const_mul 2).div_const (sqrt g))).const_mul
        (exp (growth g * R)) using 1; simp
  have hs := Real.continuous_sqrt.tendsto 0 |>.comp hm
  simp only [sqrt_zero] at hs
  apply squeeze_zero_norm (fun j => ?_) hs
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using compact_profile_bound hg (f j) (hx j))

end YMEP.KinkResidual
