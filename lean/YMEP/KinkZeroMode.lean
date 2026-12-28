import YMEP.KinkDarboux

/-!
# Kernel projection of the strand Hessian

RSSET source: Blanco-Pillado et al., Effective Actions for Domain Wall
Dynamics, arXiv:2411.13521v2, §§2–4,
https://arxiv.org/html/2411.13521v2 . Only the kernel projection and
kinetic coefficient are transported. The profile and cosine potential are
EP's sine-Gordon kink, not the source's phi-four profile. The two-component
lift is stated explicitly; its realization in the physical normal bundle
and its boundary amplitude remain local matching questions.

The following are exact identities of quadratic forms. They do not replace
the nonlinear action with its Hessian at finite perturbation amplitude.
-/

namespace YMEP.KinkZeroMode

open Real Filter MeasureTheory
open scoped Topology

noncomputable def χ (x : ℝ) : ℝ := YMEP.FK.sech x
noncomputable def χ' (x : ℝ) : ℝ := -χ x * tanh x
noncomputable def transverse (x : ℝ) : ℝ :=
  (χ' x) ^ 2 + cos (YMEP.FK.kink x) * (χ x) ^ 2
noncomputable def primitive (x : ℝ) : ℝ := -tanh x * (χ x) ^ 2

theorem kernel_hasDeriv (x : ℝ) : HasDerivAt χ (χ' x) x := by
  change HasDerivAt YMEP.FK.sech (χ' x) x
  exact (YMEP.FK.sech_hasDerivAt x).congr_deriv (by dsimp [χ', χ]; ring)

theorem kernel_sq_integrable : Integrable (fun x => (χ x) ^ 2) := YMEP.FK.sech_sq_integrable

theorem kernel_sq_integral : (∫ x : ℝ, (χ x) ^ 2) = 2 := by
  have h := integral_of_hasDerivAt_of_tendsto YMEP.FK.tanh_hasDerivAt
    kernel_sq_integrable YMEP.FK.tendsto_tanh_atBot YMEP.FK.tendsto_tanh_atTop
  norm_num at h ⊢
  exact h

theorem transverse_formula (x : ℝ) : transverse x = (2 - 3 * (χ x) ^ 2) * (χ x) ^ 2 := by
  have h := YMEP.KinkDarboux.sech_tanh_identity x
  have hcos := YMEP.FK.bps_density x
  dsimp [transverse, χ', χ]
  linear_combination (YMEP.FK.sech x) ^ 2 * h + (YMEP.FK.sech x) ^ 2 * hcos

theorem transverse_bound (x : ℝ) : |transverse x| ≤ 2 * (χ x) ^ 2 := by
  rw [transverse_formula, abs_le]
  have h := YMEP.KinkDarboux.sech_tanh_identity x
  have hs : 0 ≤ (χ x) ^ 2 := sq_nonneg _
  have hle : (χ x) ^ 2 ≤ 1 := by dsimp [χ]; nlinarith [sq_nonneg (tanh x)]
  have hp := mul_nonneg hs (sub_nonneg.mpr hle)
  constructor <;> nlinarith [sq_nonneg ((χ x) ^ 2)]

theorem transverse_integrable : Integrable transverse := by
  have hc : Continuous transverse := by
    have hχ : Continuous χ := continuous_iff_continuousAt.mpr fun x => (kernel_hasDeriv x).continuousAt
    have he : transverse = fun x => (2 - 3 * (χ x) ^ 2) * (χ x) ^ 2 := by
      funext x; exact transverse_formula x
    rw [he]; fun_prop
  apply (kernel_sq_integrable.const_mul 2).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using transverse_bound x

theorem primitive_hasDeriv (x : ℝ) : HasDerivAt primitive (transverse x) x := by
  have h := (YMEP.FK.tanh_hasDerivAt x).neg.mul ((kernel_hasDeriv x).pow 2)
  change HasDerivAt primitive _ x at h
  apply h.congr_deriv
  rw [transverse_formula]
  have ht := YMEP.KinkDarboux.sech_tanh_identity x
  dsimp [χ']
  change _ = _
  dsimp [χ] at *
  linear_combination 2 * (YMEP.FK.sech x) ^ 2 * ht

theorem primitive_polynomial (x : ℝ) : primitive x = tanh x ^ 3 - tanh x := by
  have h := YMEP.KinkDarboux.sech_tanh_identity x
  dsimp [primitive, χ]
  linear_combination -tanh x * h

theorem primitive_atTop : Tendsto primitive atTop (𝓝 0) := by
  have h := (YMEP.FK.tendsto_tanh_atTop.pow 3).sub YMEP.FK.tendsto_tanh_atTop
  simp only [one_pow, sub_self] at h
  exact h.congr fun x => (primitive_polynomial x).symm

theorem primitive_atBot : Tendsto primitive atBot (𝓝 0) := by
  have h := (YMEP.FK.tendsto_tanh_atBot.pow 3).sub YMEP.FK.tendsto_tanh_atBot
  norm_num at h
  exact h.congr fun x => (primitive_polynomial x).symm

theorem transverse_integral : (∫ x : ℝ, transverse x) = 0 := by
  simpa using integral_of_hasDerivAt_of_tendsto primitive_hasDeriv transverse_integrable
    primitive_atBot primitive_atTop

/-- A real kernel amplitude and any sum of squared tangential derivatives.
The potential term cancels after integration; it is never discarded. -/
theorem projected_action (a p : ℝ) :
    (∫ x : ℝ, a ^ 2 * transverse x + p * (χ x) ^ 2) = 2 * p := by
  rw [integral_add (transverse_integrable.const_mul _) (kernel_sq_integrable.const_mul _),
    integral_const_mul, integral_const_mul, transverse_integral, kernel_sq_integral]
  ring

/-- The infinitesimal displacement profile is K'=2χ; its kinetic norm is 8. -/
theorem translation_norm : (∫ x : ℝ, (2 * χ x) ^ 2) = 8 := by
  have he : (fun x => (2 * χ x) ^ 2) = fun x => 4 * (χ x) ^ 2 := by funext x; ring
  rw [he, integral_const_mul, kernel_sq_integral]
  norm_num

theorem two_component_projection (a b p r : ℝ) :
    (∫ x : ℝ, (a ^ 2 + b ^ 2) * transverse x + (p + r) * (χ x) ^ 2) =
      2 * (p + r) := by
  rw [integral_add (transverse_integrable.const_mul _) (kernel_sq_integrable.const_mul _),
    integral_const_mul, integral_const_mul, transverse_integral, kernel_sq_integral]
  ring

/-- Rotation of two real amplitudes induces precisely the U(1) kinetic term. -/
theorem covariant_pair (a b da db ω : ℝ) :
    Complex.normSq (((da : ℂ) + Complex.I * (db : ℂ)) +
      Complex.I * (ω : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))) =
      (da - ω * b) ^ 2 + (db + ω * a) ^ 2 := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Differentiating a moving oriented orthonormal frame produces its
connection in the kinetic action. θ' is derived from that frame motion. -/
theorem rotating_frame_derivative {θ : ℝ → ℝ} {z : ℝ → ℂ} {ω x : ℝ} {dz : ℂ}
    (hθ : HasDerivAt θ ω x) (hz : HasDerivAt z dz x) :
    HasDerivAt (fun y => Complex.exp (Complex.I * (θ y : ℂ)) * z y)
      (Complex.exp (Complex.I * (θ x : ℂ)) *
        (dz + Complex.I * (ω : ℂ) * z x)) x := by
  exact (((hθ.ofReal_comp.const_mul Complex.I).cexp).mul hz).congr_deriv (by ring)

theorem rotating_frame_kinetic (θ : ℝ) (z dz : ℂ) (ω : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) * (dz + Complex.I * (ω : ℂ) * z)‖ ^ 2 =
      ‖dz + Complex.I * (ω : ℂ) * z‖ ^ 2 := by
  have he : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The physical normalization is restored from the local kink energy.
This is the coefficient T/2 of the quadratic displacement action. -/
theorem local_kinetic_coefficient {g : ℝ} (hg : 0 < g) :
    (∫ x, YMEP.FK.dens g x) / 2 = 4 * sqrt g := by
  rw [YMEP.FK.kink_energy_g g hg]
  ring

theorem physical_translation_kinetic {g : ℝ} (hg : 0 < g) :
    (∫ x : ℝ, g / 2 * (2 * χ (x / sqrt g) / sqrt g) ^ 2) = 4 * sqrt g := by
  have he : (fun x : ℝ => g / 2 * (2 * χ (x / sqrt g) / sqrt g) ^ 2) =
      fun x => YMEP.FK.dens g x / 2 := by
    funext x
    rw [YMEP.FK.dens_eq g x hg]
    have hs := Real.sq_sqrt hg.le
    have hn : sqrt g ≠ 0 := (sqrt_pos.mpr hg).ne'
    dsimp [χ]
    field_simp
    nlinarith
  rw [he]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, YMEP.FK.kink_energy_g g hg]
  ring

theorem physical_transverse_cancellation (g : ℝ) :
    (∫ x : ℝ, (4 / g) * transverse (x / sqrt g)) = 0 := by
  rw [integral_const_mul, Measure.integral_comp_div, transverse_integral]
  simp

/-- Composition with the already attained normal-disk extension is explicit
about its boundary amplitude and its resulting coefficient. -/
theorem projected_boundary_cost (g q a : ℝ) :
    4 * sqrt g * YMEP.NormalDisk.energy q
      (YMEP.NormalDisk.extension q a) (YMEP.NormalDisk.slope q a) =
      4 * sqrt g * |q| * a ^ 2 := by
  rw [YMEP.NormalDisk.minimum_energy]
  ring

/-- The same nonzero amplitude and coefficient in the unit sector remove
both from the relative cost. C may include the angular factor 2π.
This states the shared normalization explicitly instead of fitting it. -/
theorem relative_boundary_cost {C a : ℝ} (hC : C ≠ 0) (ha : a ≠ 0) (q : ℝ) :
    (C * YMEP.NormalDisk.energy q (YMEP.NormalDisk.extension q a)
      (YMEP.NormalDisk.slope q a)) /
    (C * YMEP.NormalDisk.energy 1 (YMEP.NormalDisk.extension 1 a)
      (YMEP.NormalDisk.slope 1 a)) = |q| := by
  rw [YMEP.NormalDisk.minimum_energy, YMEP.NormalDisk.minimum_energy]
  norm_num
  field_simp


end YMEP.KinkZeroMode
