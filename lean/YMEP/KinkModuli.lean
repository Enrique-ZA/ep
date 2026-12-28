import YMEP.CovariantSigmaBridge
import YMEP.KinkZeroMode
import YMEP.NormalConnectionHolonomy

/-!
# Finite-width action of the actual kink moduli

RSSET: Nitta, arXiv:1207.6958v2, §III.2;
Eto, arXiv:1504.00753, (2.1), (2.26)–(2.30), (4.1).
The integrated tangent-vector metric is transported; EP's existing round
completion, original cosine potential, stiffness and kink set all scales.
The exact promoted-profile pullback is distinguished from eliminating
massive modes and from an independently chosen family operator.
The extra longitudinal coordinate is distinct from the equivariant
coordinate that produced the original unit-sector potential.
-/

namespace YMEP.KinkModuli

open Real MeasureTheory

noncomputable def radial (g X x : ℝ) : ℝ := YMEP.FK.sech ((x - X) / sqrt g)
noncomputable def wallNormal (g X χ x : ℝ) : Fin 3 → ℝ :=
  ![radial g X x * cos χ, radial g X x * sin χ, -tanh ((x - X) / sqrt g)]

/-- This is the normal field of the existing nonlinear completion, at its
actual kink profile, rather than a new vector chosen at the core. -/
theorem wall_normal_identification (g X χ x : ℝ) :
    wallNormal g X χ x = YMEP.CovariantSigmaBridge.normalCoefficients
      (YMEP.FK.kink ((x - X) / sqrt g)) χ := by
  simp [wallNormal, radial, YMEP.CovariantSigmaBridge.normalCoefficients,
    YMEP.FK.sin_half_kink, YMEP.FK.cos_half_kink]

theorem wall_normal_unit (g X χ x : ℝ) :
    ∑ i, (wallNormal g X χ x i) ^ 2 = 1 := by
  have h := YMEP.KinkDarboux.sech_tanh_identity ((x - X) / sqrt g)
  simp only [wallNormal, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
     Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  dsimp [radial]
  linear_combination YMEP.FK.sech ((x - X) / sqrt g) ^ 2 *
    (Real.sin_sq_add_cos_sq χ) + h

theorem normal_component_derivatives {X χ : ℝ → ℝ} {s p k : ℝ}
    (hX : HasDerivAt X p s) (hχ : HasDerivAt χ k s) (g x : ℝ) :
    HasDerivAt (fun y => wallNormal g (X y) (χ y) x 0)
      (radial g (X s) x * tanh ((x - X s) / sqrt g) * p / sqrt g * cos (χ s) -
        radial g (X s) x * sin (χ s) * k) s ∧
    HasDerivAt (fun y => wallNormal g (X y) (χ y) x 1)
      (radial g (X s) x * tanh ((x - X s) / sqrt g) * p / sqrt g * sin (χ s) +
        radial g (X s) x * cos (χ s) * k) s ∧
    HasDerivAt (fun y => wallNormal g (X y) (χ y) x 2)
      ((radial g (X s) x) ^ 2 * p / sqrt g) s := by
  have hz := ((hasDerivAt_const s x).sub hX).div_const (sqrt g)
  have hc := (YMEP.FK.sech_hasDerivAt ((x - X s) / sqrt g)).comp s hz
  have ht := (YMEP.FK.tanh_hasDerivAt ((x - X s) / sqrt g)).comp s hz
  refine ⟨?_, ?_, ?_⟩
  · exact (hc.mul hχ.cos).congr_deriv (by dsimp [radial]; ring)
  · exact (hc.mul hχ.sin).congr_deriv (by dsimp [radial]; ring)
  · exact ht.neg.congr_deriv (by dsimp [radial]; ring)

/-- Include the local SO(2) connection in the actual differentiated field. -/
noncomputable def covariantVelocity (g X χ p k ω x : ℝ) : Fin 3 → ℝ :=
  let c := radial g X x
  let t := tanh ((x - X) / sqrt g)
  ![c * t * p / sqrt g * cos χ - c * sin χ * (k + ω),
    c * t * p / sqrt g * sin χ + c * cos χ * (k + ω),
    c ^ 2 * p / sqrt g]

theorem covariant_velocity_norm (g X χ p k ω x : ℝ) :
    (∑ i, (covariantVelocity g X χ p k ω x i) ^ 2) =
      (radial g X x) ^ 2 * (p ^ 2 / (sqrt g) ^ 2 + (k + ω) ^ 2) := by
  have h := YMEP.KinkDarboux.sech_tanh_identity ((x - X) / sqrt g)
  simp only [covariantVelocity, Fin.sum_univ_succ, Fin.isValue,
    Matrix.cons_val_zero, 
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  dsimp [radial]
  linear_combination
    (YMEP.FK.sech ((x - X) / sqrt g) ^ 2 * tanh ((x - X) / sqrt g) ^ 2 *
      p ^ 2 / (sqrt g) ^ 2 + YMEP.FK.sech ((x - X) / sqrt g) ^ 2 * (k + ω) ^ 2) *
      (Real.sin_sq_add_cos_sq χ) +
    YMEP.FK.sech ((x - X) / sqrt g) ^ 2 * p ^ 2 / (sqrt g) ^ 2 * h

noncomputable def kineticDensity (g X χ p k ω x : ℝ) : ℝ :=
  2 * g * ∑ i, (covariantVelocity g X χ p k ω x i) ^ 2

noncomputable def reducedKinetic (g p k ω : ℝ) : ℝ :=
  4 * sqrt g * p ^ 2 + 4 * g * sqrt g * (k + ω) ^ 2

theorem kinetic_density_reduction {g : ℝ} (hg : 0 < g) (X χ p k ω x : ℝ) :
    kineticDensity g X χ p k ω x =
      (2 * p ^ 2 + 2 * g * (k + ω) ^ 2) * (radial g X x) ^ 2 := by
  rw [kineticDensity, covariant_velocity_norm, Real.sq_sqrt hg.le]
  field_simp

theorem radial_sq_integral {g : ℝ} (hg : 0 < g) (X : ℝ) :
    (∫ x : ℝ, (radial g X x) ^ 2) = 2 * sqrt g := by
  unfold radial
  rw [integral_sub_right_eq_self (fun y : ℝ => YMEP.FK.sech (y / sqrt g) ^ 2) X,
    Measure.integral_comp_div (fun y : ℝ => YMEP.FK.sech y ^ 2),
    abs_of_pos (sqrt_pos.mpr hg)]
  change sqrt g * (∫ y : ℝ, YMEP.KinkZeroMode.χ y ^ 2) = _
  rw [YMEP.KinkZeroMode.kernel_sq_integral]
  ring

/-- Finite transverse width is integrated exactly. There is no delta-core
approximation and no freely normalized angular kinetic coefficient. -/
theorem integrated_kinetic {g : ℝ} (hg : 0 < g) (X χ p k ω : ℝ) :
    (∫ x : ℝ, kineticDensity g X χ p k ω x) = reducedKinetic g p k ω := by
  simp_rw [kinetic_density_reduction hg]
  rw [integral_const_mul, radial_sq_integral hg]
  dsimp [reducedKinetic]
  ring

theorem tension_normalized_kinetic {g : ℝ} (hg : 0 < g) (p k ω : ℝ) :
    reducedKinetic g p k ω / (8 * sqrt g) = (p ^ 2 + g * (k + ω) ^ 2) / 2 := by
  have hn := (sqrt_pos.mpr hg).ne'
  dsimp [reducedKinetic]
  field_simp
  ring

theorem gauge_kinetic (g p k ω w : ℝ) :
    reducedKinetic g p (k - w) (ω + w) = reducedKinetic g p k ω := by
  dsimp [reducedKinetic]
  ring

/-- The phase metric comes from the actual SO(2) orbit, whereas p is a
transverse displacement derivative. Their physical-coordinate ratio is g. -/
theorem phase_translation_ratio {g : ℝ} (hg : 0 < g) :
    reducedKinetic g 0 1 0 / reducedKinetic g 1 0 0 = g := by
  have hn := (sqrt_pos.mpr hg).ne'
  dsimp [reducedKinetic]
  norm_num
  field_simp

/-- The normalized connection eigenfield induces the same covariant
longitudinal wave number in the integrated nonlinear profile family. -/
theorem connection_velocity_reduction (ω : ℝ → ℝ) (g k s : ℝ) :
    reducedKinetic g 0 (k - ω s) (ω s) = 4 * g * sqrt g * k ^ 2 := by
  dsimp [reducedKinetic]
  ring

/-- This uses the actual covariant derivative of the variable-connection
mode, not merely a prescribed constant phase increment. -/
theorem integrated_mode_kinetic (ω : ℝ → ℝ) (hω : Continuous ω)
    {g : ℝ} (hg : 0 < g) (X k s : ℝ) :
    (∫ x : ℝ, 2 * g * (radial g X x) ^ 2 *
      ‖YMEP.NormalConnectionHolonomy.covariantOperator ω
        (YMEP.NormalConnectionHolonomy.mode ω k) s‖ ^ 2) =
          4 * g * sqrt g * k ^ 2 := by
  rw [YMEP.NormalConnectionHolonomy.mode_equation ω hω, norm_mul,
    YMEP.NormalConnectionHolonomy.mode_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have he : (fun x : ℝ => 2 * g * (radial g X x) ^ 2 * k ^ 2) =
      fun x => (2 * g * k ^ 2) * (radial g X x) ^ 2 := by funext x; ring
  rw [he, integral_const_mul, radial_sq_integral hg]
  ring

noncomputable def gradientFactor (g k : ℝ) : ℝ := 1 + g * k ^ 2
noncomputable def gradientCost (g k : ℝ) : ℝ :=
  8 * sqrt g * sqrt (gradientFactor g k)

theorem gradient_factor_pos {g : ℝ} (hg : 0 < g) (k : ℝ) :
    0 < gradientFactor g k := by dsimp [gradientFactor]; positivity

/-- At a constant internal gradient, keep the original potential and relax
its transverse profile. This is distinct from removing that potential. -/
theorem gradient_density {g : ℝ} (hg : 0 < g) (k φ v : ℝ) :
    YMEP.StrandEnergy.density g φ v + 2 * g * k ^ 2 * sin (φ / 2) ^ 2 =
      YMEP.CovariantSigmaBridge.jointDensity g (sqrt (gradientFactor g k)) φ v := by
  rw [YMEP.CovariantSigmaBridge.jointDensity,
    Real.sq_sqrt (gradient_factor_pos hg k).le,
    YMEP.StrandEnergy.density, YMEP.StrandEnergy.potential_half_angle]
  dsimp [gradientFactor]
  ring

theorem relaxed_gradient_minimum {g : ℝ} (hg : 0 < g) (k : ℝ) :
    ∃ f : YMEP.KinkVariational.UnitWall (g / (gradientFactor g k)),
      YMEP.CovariantSigmaBridge.jointEnergy g (sqrt (gradientFactor g k)) f.u f.v =
        gradientCost g k ∧
      ∀ h : YMEP.KinkVariational.UnitWall (g / (gradientFactor g k)),
        YMEP.CovariantSigmaBridge.jointEnergy g (sqrt (gradientFactor g k)) f.u f.v ≤
          YMEP.CovariantSigmaBridge.jointEnergy g (sqrt (gradientFactor g k)) h.u h.v := by
  have hp := gradient_factor_pos hg k
  have h := YMEP.CovariantSigmaBridge.joint_attained_minimum hg (sqrt_pos.mpr hp).ne'
  have hs : (sqrt (gradientFactor g k)) ^ 2 = gradientFactor g k := Real.sq_sqrt hp.le
  rw [hs] at h
  simpa only [abs_of_pos (sqrt_pos.mpr hp), gradientCost] using h

theorem gradient_quadratic_error {g : ℝ} (hg : 0 ≤ g) (k : ℝ) :
    0 ≤ 8 * sqrt g + reducedKinetic g 0 k 0 - gradientCost g k ∧
    8 * sqrt g + reducedKinetic g 0 k 0 - gradientCost g k ≤
      g ^ 2 * sqrt g * k ^ 4 := by
  have h := YMEP.KinkVariational.sqrt_remainder_bounds (mul_nonneg hg (sq_nonneg k))
  have hp : 0 ≤ 8 * sqrt g := by positivity
  have h₁ := mul_nonneg hp h.1
  have h₂ := mul_le_mul_of_nonneg_left h.2 hp
  dsimp [gradientCost, gradientFactor, reducedKinetic]
  constructor <;> nlinarith

/-- Source normalization travels with a coordinate rescaling. Making the
quadratic coefficient unity cannot choose a physical response ratio. -/
theorem charge_stiffness_rescaling (Q C a : ℝ) (ha : a ≠ 0) :
    (Q / a) ^ 2 / (C / a ^ 2) = Q ^ 2 / C := by
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 ha)]

end YMEP.KinkModuli
