import YMEP.WeightedFraming
import YMEP.KinkVariational
import YMEP.NormalEPBridge
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# A common nonlinear action for the strand phase and covariant framing mode

RSSET source: Nitta, arXiv:1412.7681v2, §IV.2 and the Scherk–Schwarz
reduction; see https://arxiv.org/html/1412.7681 .

The transported structure is the round target metric and the potential
induced by its angular derivative. Local g fixes the metric coefficient;
the unit angular sector is exactly the existing StrandEnergy density.
The higher sectors retain the angular index squared in the induced
potential. They are not obtained by deleting the cosine term.

This constructs an explicit covariant nonlinear completion and its attained
sector cost. Its use as the physical normal action requires the same normal
geometry and admissibility constraints. In particular, a free sigma field
cannot simply be called a geometrical Gauss normal: Capovilla–Guven,
https://arxiv.org/html/cond-mat/0505429 , retains orthogonality to the surface.
-/

namespace YMEP.CovariantSigmaBridge

open Real MeasureTheory

noncomputable def quadratic (A B C x y : ℝ) : ℝ := A * x ^ 2 + 2 * B * x * y + C * y ^ 2

/-- Elasticity's isotropic symmetric tangent metric: quarter-turn
invariance already fixes both independent anisotropic coefficients. -/
theorem isotropic_quadratic_coefficients (A B C : ℝ)
    (h : ∀ x y, quadratic A B C (-y) x = quadratic A B C x y) :
    A = C ∧ B = 0 := by
  have h₁ := h 1 0
  have h₂ := h 1 1
  dsimp [quadratic] at h₁ h₂
  constructor <;> nlinarith

theorem isotropic_quadratic_form (A B C : ℝ)
    (h : ∀ x y, quadratic A B C (-y) x = quadratic A B C x y) (x y : ℝ) :
    quadratic A B C x y = A * (x ^ 2 + y ^ 2) := by
  obtain ⟨hA, hB⟩ := isotropic_quadratic_coefficients A B C h
  dsimp [quadratic]
  rw [hB, ← hA]
  ring

theorem spherical_normal_unit (φ χ : ℝ) :
    (sin (φ / 2) * cos χ) ^ 2 + (sin (φ / 2) * sin χ) ^ 2 + cos (φ / 2) ^ 2 = 1 := by
  linear_combination sin (φ / 2) ^ 2 * (Real.sin_sq_add_cos_sq χ) +
    (Real.sin_sq_add_cos_sq (φ / 2))

noncomputable def normalCoefficients (φ χ : ℝ) : Fin 3 → ℝ :=
  ![sin (φ / 2) * cos χ, sin (φ / 2) * sin χ, cos (φ / 2)]

/-- A normal-frame construction satisfies the geometric constraint as well
as the unit-sphere constraint. The frame is local geometric input. -/
theorem normal_section_admissible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : Fin 3 → V) (he : Orthonormal ℝ e) (t : V)
    (hnormal : ∀ i, inner ℝ (e i) t = 0) (φ χ : ℝ) :
    ‖∑ i, normalCoefficients φ χ i • e i‖ ^ 2 = 1 ∧
      inner ℝ (∑ i, normalCoefficients φ χ i • e i) t = 0 := by
  constructor
  · have hi : ‖∑ i, normalCoefficients φ χ i • e i‖ ^ 2 =
        ∑ i, (normalCoefficients φ χ i) ^ 2 := by
      simpa [pow_two] using he.inner_sum (normalCoefficients φ χ) (normalCoefficients φ χ) Finset.univ
    rw [hi]
    simpa [normalCoefficients, Fin.sum_univ_succ, add_assoc] using spherical_normal_unit φ χ
  · simp [sum_inner, inner_smul_left, hnormal]

/-- The complete radial and angular parts of the round target metric. -/
theorem spherical_metric (φ χ v κ : ℝ) :
    ((v / 2 * cos (φ / 2) * cos χ) ^ 2 +
      (v / 2 * cos (φ / 2) * sin χ) ^ 2 + (-v / 2 * sin (φ / 2)) ^ 2) +
    ((-κ * sin (φ / 2) * sin χ) ^ 2 + (κ * sin (φ / 2) * cos χ) ^ 2) =
      v ^ 2 / 4 + κ ^ 2 * sin (φ / 2) ^ 2 := by
  linear_combination (v ^ 2 / 4 * cos (φ / 2) ^ 2 + κ ^ 2 * sin (φ / 2) ^ 2) *
    (Real.sin_sq_add_cos_sq χ) + v ^ 2 / 4 * (Real.sin_sq_add_cos_sq (φ / 2))

theorem spherical_radial_derivatives {φ : ℝ → ℝ} {v x : ℝ}
    (hφ : HasDerivAt φ v x) (χ : ℝ) :
    HasDerivAt (fun y => sin (φ y / 2) * cos χ)
      (v / 2 * cos (φ x / 2) * cos χ) x ∧
    HasDerivAt (fun y => sin (φ y / 2) * sin χ)
      (v / 2 * cos (φ x / 2) * sin χ) x ∧
    HasDerivAt (fun y => cos (φ y / 2)) (-v / 2 * sin (φ x / 2)) x := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((hφ.div_const 2).sin).mul_const (cos χ)).congr_deriv (by ring)
  · exact (((hφ.div_const 2).sin).mul_const (sin χ)).congr_deriv (by ring)
  · exact ((hφ.div_const 2).cos).congr_deriv (by ring)

noncomputable def jointDensity (g q φ v : ℝ) : ℝ :=
  g / 2 * v ^ 2 + q ^ 2 * (1 - cos φ)

/-- Within the round two-derivative class, the actual supplied unit-strand
density fixes the scale and angular coefficient. No minimized-energy
identity is used as a premise. -/
theorem unit_restriction_parameters (A κ g : ℝ)
    (h : ∀ φ v, A * (v ^ 2 / 4 + κ ^ 2 * sin (φ / 2) ^ 2) =
      YMEP.StrandEnergy.density g φ v) : A = 2 * g ∧ A * κ ^ 2 = 2 := by
  have h₁ := h 0 2
  have h₂ := h π 0
  norm_num [YMEP.StrandEnergy.density] at h₁ h₂
  constructor <;> nlinarith

theorem all_sector_reduction_forced (A κ g : ℝ)
    (h : ∀ φ v, A * (v ^ 2 / 4 + κ ^ 2 * sin (φ / 2) ^ 2) =
      YMEP.StrandEnergy.density g φ v) (q φ v : ℝ) :
    A * (v ^ 2 / 4 + (q * κ) ^ 2 * sin (φ / 2) ^ 2) = jointDensity g q φ v := by
  obtain ⟨hA, hκ⟩ := unit_restriction_parameters A κ g h
  rw [jointDensity, YMEP.StrandEnergy.potential_half_angle]
  linear_combination (v ^ 2 / 4) * hA + (q ^ 2 * sin (φ / 2) ^ 2) * hκ

theorem metric_reduction {g : ℝ} (hg : 0 < g) (q φ v : ℝ) :
    2 * g * (v ^ 2 / 4 + (q / sqrt g) ^ 2 * sin (φ / 2) ^ 2) = jointDensity g q φ v := by
  have hs : g * (q / sqrt g) ^ 2 = q ^ 2 := by
    rw [div_pow, Real.sq_sqrt hg.le]
    field_simp
  rw [jointDensity, YMEP.StrandEnergy.potential_half_angle]
  linear_combination 2 * sin (φ / 2) ^ 2 * hs

theorem joint_unit_density (g φ v : ℝ) :
    jointDensity g 1 φ v = YMEP.StrandEnergy.density g φ v := by
  simp [jointDensity, YMEP.StrandEnergy.density]

theorem covariant_mode_norm (N : ℤ) (a δ θ : ℝ) :
    ‖YMEP.NormalEP.covariantMode N a δ (θ : ℂ)‖ ^ 2 = ((N : ℝ) + δ) ^ 2 * a ^ 2 := by
  rw [YMEP.NormalEP.covariant_eigenvalue, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, YMEP.NormalEP.mode_norm_sq]

noncomputable def fieldDensity (g : ℝ) (N : ℤ) (δ u v θ : ℝ) : ℝ :=
  4 * (‖YMEP.NormalEP.mode N v (θ : ℂ)‖ ^ 2 +
    ‖YMEP.NormalEP.covariantMode N u δ (θ : ℂ)‖ ^ 2 / g) /
      (1 + ‖YMEP.NormalEP.mode N u (θ : ℂ)‖ ^ 2) ^ 2

theorem field_density_reduction {g : ℝ} (hg : 0 < g) (N : ℤ) (δ u v θ : ℝ) :
    fieldDensity g N δ u v θ =
      YMEP.WeightedFraming.density (((N : ℝ) + δ) / sqrt g) u v := by
  rw [fieldDensity, YMEP.NormalEP.mode_norm_sq, YMEP.NormalEP.mode_norm_sq,
    covariant_mode_norm]
  dsimp [YMEP.WeightedFraming.density]
  rw [div_pow, Real.sq_sqrt hg.le]
  ring

/-- One common nonlinear density produces the covariant angular term and
the periodic real scalar term, with the same local stiffness. -/
theorem joint_field_density {g : ℝ} (hg : 0 < g) (N : ℤ) (δ u v θ : ℝ) :
    2 * g * fieldDensity g N δ u v θ =
      jointDensity g ((N : ℝ) + δ) (YMEP.WeightedFraming.phase u)
        (YMEP.WeightedFraming.phaseSlope u v) := by
  rw [field_density_reduction hg, YMEP.WeightedFraming.restored_density hg]
  rfl

noncomputable def jointEnergy (g q : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x, jointDensity g q (u x) (v x)

theorem joint_energy_rescaling {q : ℝ} (hq : q ≠ 0) (g : ℝ) (u v : ℝ → ℝ) :
    jointEnergy g q u v = q ^ 2 * YMEP.KinkVariational.energy (g / q ^ 2) u v := by
  have he : (fun x => jointDensity g q (u x) (v x)) =
      fun x => q ^ 2 * YMEP.StrandEnergy.density (g / q ^ 2) (u x) (v x) := by
    funext x
    dsimp [jointDensity, YMEP.StrandEnergy.density]
    field_simp [hq]
  rw [jointEnergy, he, integral_const_mul]
  rfl

theorem scaled_global_cost {g q : ℝ} (hg : 0 ≤ g) (hq : q ≠ 0) :
    q ^ 2 * (8 * sqrt (g / q ^ 2)) = 8 * sqrt g * |q| := by
  rw [Real.sqrt_div hg, Real.sqrt_sq_eq_abs]
  have hn : |q| ≠ 0 := abs_ne_zero.mpr hq
  field_simp [hn]
  rw [sq_abs]
  ring

theorem joint_attained_minimum {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) :
    ∃ f : YMEP.KinkVariational.UnitWall (g / q ^ 2),
      jointEnergy g q f.u f.v = 8 * sqrt g * |q| ∧
      ∀ h : YMEP.KinkVariational.UnitWall (g / q ^ 2),
        jointEnergy g q f.u f.v ≤ jointEnergy g q h.u h.v := by
  have hscale : 0 < g / q ^ 2 := div_pos hg (sq_pos_of_ne_zero hq)
  obtain ⟨f, hf, hmin⟩ := YMEP.KinkVariational.attained_minimum hscale
  refine ⟨f, ?_, ?_⟩
  · rw [joint_energy_rescaling hq, hf, scaled_global_cost hg.le hq]
  · intro h
    rw [joint_energy_rescaling hq, joint_energy_rescaling hq]
    exact mul_le_mul_of_nonneg_left (hmin h) (sq_nonneg q)

noncomputable def sectorEnergy (g q : ℝ) : ℝ :=
  jointEnergy g q (YMEP.KinkVariational.profile (g / q ^ 2))
    (YMEP.KinkVariational.slope (g / q ^ 2))

theorem sector_profile_formula {g : ℝ} (hg : 0 < g) (q x : ℝ) :
    YMEP.KinkVariational.profile (g / q ^ 2) x =
      YMEP.FK.kink (|q| * x / sqrt g) := by
  by_cases hq : q = 0
  · subst q; simp [YMEP.KinkVariational.profile]
  · rw [YMEP.KinkVariational.profile, Real.sqrt_div hg.le, Real.sqrt_sq_eq_abs]
    congr 1
    rw [div_div_eq_mul_div]
    ring

theorem sector_energy {g : ℝ} (hg : 0 < g) (q : ℝ) :
    sectorEnergy g q = 8 * sqrt g * |q| := by
  by_cases hq : q = 0
  · subst q
    simp [sectorEnergy, jointEnergy, jointDensity, YMEP.KinkVariational.slope]
  · have hscale : 0 < g / q ^ 2 := div_pos hg (sq_pos_of_ne_zero hq)
    rw [sectorEnergy, joint_energy_rescaling hq, YMEP.KinkVariational.minimum_energy hscale,
      scaled_global_cost hg.le hq]

theorem sector_relative_cost {g : ℝ} (hg : 0 < g) (q : ℝ) :
    sectorEnergy g q / sectorEnergy g 1 = |q| := by
  rw [sector_energy hg, sector_energy hg]
  have hn := (sqrt_pos.mpr hg).ne'
  simp only [abs_one, mul_one]
  field_simp

/-- Calibration by the actual unit-sector minimum gives the mass rule.
The geometry selecting this joint action is stated separately. -/
theorem calibrated_mass {g : ℝ} (hg : 0 < g) (m₀ N δ : ℝ) :
    m₀ * (sectorEnergy g (N + δ) / sectorEnergy g 1) =
      YMEP.Strand.strandMass m₀ N δ := by
  rw [sector_relative_cost hg]
  rfl

end YMEP.CovariantSigmaBridge
