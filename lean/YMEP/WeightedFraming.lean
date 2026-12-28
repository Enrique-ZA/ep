import YMEP.NonlinearBoundary
import YMEP.BoundaryPhase

/-!
# A nonlinear weighted framing action with an attained boundary minimum

RSSET source: M. Nitta, Fractional instantons and bions in the O(N) model
with twisted boundary conditions, arXiv:1412.7681v2, §IV.2,
https://arxiv.org/html/1412.7681 .
Cargo: the round O(3)/CP1 target metric in stereographic coordinates and
its equivariant reduction. No source coupling, radius or twist magnitude
is imported. The weight is retained throughout the variational argument.
The local strand stiffness is restored in CovariantSigmaBridge.
-/

namespace YMEP.WeightedFraming

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def density (q u v : ℝ) : ℝ :=
  4 * (v ^ 2 + q ^ 2 * u ^ 2) / (1 + u ^ 2) ^ 2
noncomputable def calibration (q u v : ℝ) : ℝ :=
  8 * |q| * u * v / (1 + u ^ 2) ^ 2
noncomputable def boundaryCost (q a : ℝ) : ℝ := 4 * |q| * a ^ 2 / (1 + a ^ 2)
noncomputable def energy (q : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, density q (u x) (v x)

theorem density_nonneg (q u v : ℝ) : 0 ≤ density q u v := by
  unfold density; positivity

theorem density_bound (q u v : ℝ) : density q u v ≤ 4 * YMEP.NormalDisk.density q u v := by
  unfold density YMEP.NormalDisk.density
  apply div_le_self (by positivity)
  nlinarith [sq_nonneg u]

theorem square_completion (q u v : ℝ) :
    density q u v + calibration q u v = 4 * (v + |q| * u) ^ 2 / (1 + u ^ 2) ^ 2 := by
  dsimp [density, calibration]
  rw [← sq_abs q]
  ring

theorem opposite_square (q u v : ℝ) :
    density q u v - calibration q u v = 4 * (v - |q| * u) ^ 2 / (1 + u ^ 2) ^ 2 := by
  dsimp [density, calibration]
  rw [← sq_abs q]
  ring

theorem calibration_bound (q u v : ℝ) : |calibration q u v| ≤ density q u v := by
  rw [abs_le]
  have hp : 0 ≤ 4 * (v + |q| * u) ^ 2 / (1 + u ^ 2) ^ 2 := by positivity
  have hm : 0 ≤ 4 * (v - |q| * u) ^ 2 / (1 + u ^ 2) ^ 2 := by positivity
  rw [← square_completion] at hp
  rw [← opposite_square] at hm
  constructor <;> linarith

theorem boundaryCost_hasDeriv (q a : ℝ) :
    HasDerivAt (boundaryCost q) (8 * |q| * a / (1 + a ^ 2) ^ 2) a := by
  unfold boundaryCost
  exact ((((hasDerivAt_id a).pow 2).const_mul (4 * |q|)).div
    (((hasDerivAt_id a).pow 2).const_add 1) (by dsimp; positivity)).congr_deriv
    (by dsimp; field_simp; ring)

theorem boundaryCost_nonneg (q a : ℝ) : 0 ≤ boundaryCost q a := by
  unfold boundaryCost; positivity

theorem boundaryCost_le (q a : ℝ) : boundaryCost q a ≤ 4 * |q| * a ^ 2 := by
  unfold boundaryCost
  exact div_le_self (by positivity) (by nlinarith [sq_nonneg a])

structure Admissible (q a : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  hasDeriv : ∀ x, HasDerivAt u (v x) x
  slope_continuous : Continuous v
  boundary : u 0 = a
  finite_energy : IntegrableOn (fun x => density q (u x) (v x)) (Ioi 0)
  core : Tendsto (fun x => boundaryCost q (u x)) atTop (𝓝 0)

theorem energy_excess {q a : ℝ} (f : Admissible q a) :
    energy q f.u f.v = boundaryCost q a +
      ∫ x in Ioi 0, 4 * (f.v x + |q| * f.u x) ^ 2 / (1 + (f.u x) ^ 2) ^ 2 := by
  have hu : Continuous f.u := continuous_iff_continuousAt.mpr fun x => (f.hasDeriv x).continuousAt
  have hc : Continuous (fun x => calibration q (f.u x) (f.v x)) := by
    unfold calibration
    exact (((continuous_const.mul hu).mul f.slope_continuous).div
      ((continuous_const.add (hu.pow 2)).pow 2) (fun x => by positivity))
  have hi : IntegrableOn (fun x => calibration q (f.u x) (f.v x)) (Ioi 0) := by
    apply f.finite_energy.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using calibration_bound q (f.u x) (f.v x)
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y => boundaryCost q (f.u y))
      (calibration q (f.u x) (f.v x)) x := by
    intro x _
    exact ((boundaryCost_hasDeriv q (f.u x)).comp x (f.hasDeriv x)).congr_deriv
      (by dsimp [calibration]; ring)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi f.core
  rw [f.boundary] at hFTC
  simp_rw [← square_completion]
  rw [integral_add f.finite_energy hi]
  unfold energy
  linarith

theorem energy_lower_bound {q a : ℝ} (f : Admissible q a) :
    boundaryCost q a ≤ energy q f.u f.v := by
  rw [energy_excess f]
  exact le_add_of_nonneg_right (integral_nonneg fun x => by positivity)

theorem extension_finite_energy (q a : ℝ) :
    IntegrableOn (fun x => density q (YMEP.NormalDisk.extension q a x)
      (YMEP.NormalDisk.slope q a x)) (Ioi 0) := by
  have hc : Continuous (fun x => density q (YMEP.NormalDisk.extension q a x)
      (YMEP.NormalDisk.slope q a x)) := by
    have hu : Continuous (YMEP.NormalDisk.extension q a) := by
      unfold YMEP.NormalDisk.extension; fun_prop
    have hv : Continuous (YMEP.NormalDisk.slope q a) := by
      unfold YMEP.NormalDisk.slope; exact hu.const_mul _
    unfold density
    exact (((hv.pow 2).add ((hu.pow 2).const_mul (q ^ 2))).const_mul 4).div
      ((continuous_const.add (hu.pow 2)).pow 2) (fun x => by positivity)
  apply ((YMEP.NormalDisk.extension_finite_energy q a).const_mul 4).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _ _)]
    exact density_bound _ _ _

theorem extension_core (q a : ℝ) :
    Tendsto (fun x => boundaryCost q (YMEP.NormalDisk.extension q a x)) atTop (𝓝 0) := by
  apply squeeze_zero (fun x => boundaryCost_nonneg _ _)
    (fun x => boundaryCost_le _ _)
  convert (YMEP.NormalDisk.extension_core q a).const_mul 4 using 1
  · funext x; ring
  · simp

noncomputable def minimizer (q a : ℝ) : Admissible q a where
  u := YMEP.NormalDisk.extension q a
  v := YMEP.NormalDisk.slope q a
  hasDeriv := YMEP.NormalDisk.extension_hasDeriv q a
  slope_continuous := by unfold YMEP.NormalDisk.slope YMEP.NormalDisk.extension; fun_prop
  boundary := YMEP.NormalDisk.extension_boundary q a
  finite_energy := extension_finite_energy q a
  core := extension_core q a

theorem minimum_energy (q a : ℝ) :
    energy q (YMEP.NormalDisk.extension q a) (YMEP.NormalDisk.slope q a) = boundaryCost q a := by
  have h := energy_excess (minimizer q a)
  simpa [minimizer, YMEP.NormalDisk.slope] using h

theorem attained_minimum (q a : ℝ) :
    ∃ f : Admissible q a, energy q f.u f.v = boundaryCost q a ∧
      ∀ h : Admissible q a, energy q f.u f.v ≤ energy q h.u h.v := by
  refine ⟨minimizer q a, minimum_energy q a, ?_⟩
  intro h
  change energy q (YMEP.NormalDisk.extension q a) (YMEP.NormalDisk.slope q a) ≤ _
  rw [minimum_energy]
  exact energy_lower_bound h

theorem unit_boundary_cost (q : ℝ) : boundaryCost q 1 = 2 * |q| := by
  dsimp [boundaryCost]; ring

/-- The fixed unit-modulus boundary has the same normalized mode cost as
the earlier flat extension, while retaining its nonlinear target metric. -/
theorem relative_cost (q : ℝ) :
    energy q (YMEP.NormalDisk.extension q 1) (YMEP.NormalDisk.slope q 1) /
      energy 1 (YMEP.NormalDisk.extension 1 1) (YMEP.NormalDisk.slope 1 1) = |q| := by
  rw [minimum_energy, minimum_energy, unit_boundary_cost, unit_boundary_cost]
  norm_num

noncomputable def phase (u : ℝ) : ℝ := 4 * arctan u
noncomputable def phaseSlope (u v : ℝ) : ℝ := 4 * v / (1 + u ^ 2)

theorem phase_hasDeriv {u : ℝ → ℝ} {v x : ℝ} (hu : HasDerivAt u v x) :
    HasDerivAt (fun y => phase (u y)) (phaseSlope (u x) v) x := by
  exact (hu.arctan.const_mul 4).congr_deriv (by dsimp [phaseSlope]; ring)

theorem phase_potential (u : ℝ) : 1 - cos (phase u) = 8 * u ^ 2 / (1 + u ^ 2) ^ 2 := by
  rw [YMEP.StrandEnergy.potential_half_angle]
  have he : phase u / 2 = 2 * arctan u := by dsimp [phase]; ring
  rw [he, YMEP.BoundaryPhase.sin_two_arctan]
  field_simp
  ring

theorem scalar_density (g q u v : ℝ) :
    2 * g * density q u v = g / 2 * phaseSlope u v ^ 2 +
      g * q ^ 2 * (1 - cos (phase u)) := by
  rw [phase_potential]
  dsimp [density, phaseSlope]
  field_simp
  ring

theorem restored_density {g : ℝ} (hg : 0 < g) (q u v : ℝ) :
    2 * g * density (q / sqrt g) u v =
      g / 2 * phaseSlope u v ^ 2 + q ^ 2 * (1 - cos (phase u)) := by
  rw [scalar_density]
  have hs : g * (q / sqrt g) ^ 2 = q ^ 2 := by
    rw [div_pow, Real.sq_sqrt hg.le]
    field_simp
  rw [hs]

theorem unit_reduction {g : ℝ} (hg : 0 < g) (u v : ℝ) :
    2 * g * density (1 / sqrt g) u v =
      YMEP.StrandEnergy.density g (phase u) (phaseSlope u v) := by
  rw [restored_density hg]
  simp only [one_pow, one_mul, YMEP.StrandEnergy.density]

theorem scaled_unit_boundary {g : ℝ} (hg : 0 < g) (q : ℝ) :
    2 * g * energy (q / sqrt g) (YMEP.NormalDisk.extension (q / sqrt g) 1)
      (YMEP.NormalDisk.slope (q / sqrt g) 1) = 4 * sqrt g * |q| := by
  rw [minimum_energy, unit_boundary_cost, abs_div, abs_of_pos (sqrt_pos.mpr hg)]
  have hs := Real.sq_sqrt hg.le
  have hn := (sqrt_pos.mpr hg).ne'
  field_simp [hn]
  rw [hs]
  ring

end YMEP.WeightedFraming
