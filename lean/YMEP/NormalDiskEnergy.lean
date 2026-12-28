import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import YMEP.StrandMass
import YMEP.HelicityMass
import YMEP.WindingSpectrum

/-!
# Normal-disk covariant energy and its attained boundary cost

RSSET source: Colbois–Provenzano–Savo, Appendix B.4, Theorem 33,
https://arxiv.org/html/2201.11100 ; Appendix C gives conformal invariance.
Cargo: a quadratic extension functional, a boundary character and flat holonomy.
No source magnitudes or physical types are imported.

For the covariant angular index q, x=-log r changes the radial mode functional
into integral_0^infinity (u'^2+q^2 u^2) dx. This file proves the sharp variational
minimum in these coordinates, including a smooth explicit minimizer for every q.
The identification of this framing-phase extension action with the EP rest-energy cost
is a physical identification to be stated in the manuscript, not a Lean axiom.
-/

namespace YMEP.NormalDisk

open Real MeasureTheory Filter Set
open scoped Topology

noncomputable def density (q u v : ℝ) : ℝ := v ^ 2 + q ^ 2 * u ^ 2
noncomputable def crossTerm (q u v : ℝ) : ℝ := 2 * |q| * u * v
noncomputable def energy (q : ℝ) (u v : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi 0, density q (u x) (v x)

theorem density_nonneg (q u v : ℝ) : 0 ≤ density q u v := by unfold density; positivity

theorem square_completion (q u v : ℝ) :
    density q u v + crossTerm q u v = (v + |q| * u) ^ 2 := by
  unfold density crossTerm
  nlinarith [sq_abs q]

theorem crossTerm_bound (q u v : ℝ) : |crossTerm q u v| ≤ density q u v := by
  unfold crossTerm density
  rw [abs_le]
  have hs := sq_abs q
  constructor <;> nlinarith [sq_nonneg (v + |q| * u), sq_nonneg (v - |q| * u)]

/-- The Jacobian in x=-log r cancels the radial Dirichlet weight. -/
theorem logarithmic_density {r : ℝ} (hr : r ≠ 0) (q f fp : ℝ) :
    density q f (-r * fp) = r * (r * fp ^ 2 + q ^ 2 * f ^ 2 / r) := by
  unfold density
  field_simp

/-- Admissibility is regularity, fixed boundary data, finite action and the natural core term.
At q=0 the core term is zero even for a constant extension. -/
structure Admissible (q a : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  hasDeriv : ∀ x, HasDerivAt u (v x) x
  slope_continuous : Continuous v
  boundary : u 0 = a
  finite_energy : IntegrableOn (fun x => density q (u x) (v x)) (Ioi 0)
  core : Tendsto (fun x => |q| * (u x) ^ 2) atTop (𝓝 0)

/-- The full excess is a nonnegative square integral; no saturation hypothesis. -/
theorem energy_excess {q a : ℝ} (f : Admissible q a) :
    energy q f.u f.v = |q| * a ^ 2 + ∫ x in Ioi 0, (f.v x + |q| * f.u x) ^ 2 := by
  have hu : Continuous f.u := continuous_iff_continuousAt.mpr fun x => (f.hasDeriv x).continuousAt
  have hv := f.slope_continuous
  have hc : Continuous (fun x => crossTerm q (f.u x) (f.v x)) := by
    unfold crossTerm
    fun_prop
  have hint : IntegrableOn (fun x => crossTerm q (f.u x) (f.v x)) (Ioi 0) := by
    apply f.finite_energy.mono' hc.aestronglyMeasurable
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using crossTerm_bound q (f.u x) (f.v x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun y => |q| * (f.u y) ^ 2)
      (crossTerm q (f.u x) (f.v x)) x := by
    intro x _
    convert ((f.hasDeriv x).pow 2).const_mul |q| using 1; simp [crossTerm]; ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint f.core
  rw [f.boundary] at hFTC
  have hs : (∫ x in Ioi 0, (f.v x + |q| * f.u x) ^ 2) =
      energy q f.u f.v + (∫ x in Ioi 0, crossTerm q (f.u x) (f.v x)) := by
    simp_rw [← square_completion]
    exact integral_add f.finite_energy hint
  unfold energy at hs ⊢
  linarith

theorem energy_lower_bound {q a : ℝ} (f : Admissible q a) :
    |q| * a ^ 2 ≤ energy q f.u f.v := by
  rw [energy_excess f]
  have h : 0 ≤ ∫ x in Ioi 0, (f.v x + |q| * f.u x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

noncomputable def extension (q a x : ℝ) : ℝ := a * exp (-|q| * x)
noncomputable def slope (q a x : ℝ) : ℝ := -|q| * extension q a x

theorem extension_hasDeriv (q a x : ℝ) :
    HasDerivAt (extension q a) (slope q a x) x := by
  change HasDerivAt (fun y => a * exp (-|q| * y)) _ x
  convert (((hasDerivAt_id x).const_mul (-|q|)).exp.const_mul a) using 1 <;>
    simp [extension, slope]; ring

theorem extension_boundary (q a : ℝ) : extension q a 0 = a := by simp [extension]

theorem extension_density (q a x : ℝ) :
    density q (extension q a x) (slope q a x) =
      2 * |q| ^ 2 * a ^ 2 * exp ((-2 * |q|) * x) := by
  have he : exp (-|q| * x) ^ 2 = exp ((-2 * |q|) * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc density q (extension q a x) (slope q a x) =
      2 * |q| ^ 2 * a ^ 2 * exp (-|q| * x) ^ 2 := by
        unfold density slope extension
        rw [← sq_abs q]
        ring
       _ = _ := by rw [he]


theorem extension_finite_energy (q a : ℝ) :
    IntegrableOn (fun x => density q (extension q a x) (slope q a x)) (Ioi 0) := by
  by_cases hq : q = 0
  · simp [hq, density, slope]
  · have hp : 0 < |q| := abs_pos.mpr hq
    simpa only [extension_density, IntegrableOn] using
      (integrableOn_exp_mul_Ioi (by linarith : -2 * |q| < 0) 0).const_mul
        (2 * |q| ^ 2 * a ^ 2)

theorem extension_core (q a : ℝ) :
    Tendsto (fun x => |q| * (extension q a x) ^ 2) atTop (𝓝 0) := by
  by_cases hq : q = 0
  · simp [hq]
  · have hp : 0 < |q| := abs_pos.mpr hq
    have ht : Tendsto (fun x : ℝ => -|q| * x) atTop atBot :=
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop_of_neg (by linarith)
    have he := (Real.tendsto_exp_atBot.comp ht).const_mul a
    have hs := (he.pow 2).const_mul |q|
    simpa [extension] using hs

noncomputable def minimizer (q a : ℝ) : Admissible q a where
  u := extension q a
  v := slope q a
  hasDeriv := extension_hasDeriv q a
  slope_continuous := by unfold slope extension; fun_prop
  boundary := extension_boundary q a
  finite_energy := extension_finite_energy q a
  core := extension_core q a

/-- Every effective signed index has an explicit attained minimum at fixed boundary amplitude. -/
theorem minimum_energy (q a : ℝ) :
    energy q (extension q a) (slope q a) = |q| * a ^ 2 := by
  have h := energy_excess (minimizer q a)
  simpa [minimizer, slope] using h

/-- This construction, unlike helicity-only rescaling, keeps the prescribed boundary amplitude. -/
theorem attained_minimum (q a : ℝ) :
    ∃ f : Admissible q a, energy q f.u f.v = |q| * a ^ 2 ∧
      ∀ g : Admissible q a, energy q f.u f.v ≤ energy q g.u g.v := by
  refine ⟨minimizer q a, minimum_energy q a, ?_⟩
  intro g
  rw [show energy q (minimizer q a).u (minimizer q a).v = |q| * a ^ 2 from minimum_energy q a]
  exact energy_lower_bound g

/-- Calibrating the unit boundary mode gives the entire relative spectrum without new values. -/
theorem calibrated_mass (m₀ N δ : ℝ) :
    m₀ * energy (N + δ) (extension (N + δ) 1) (slope (N + δ) 1) =
      YMEP.Strand.strandMass m₀ N δ := by
  rw [minimum_energy]
  simp [YMEP.Strand.strandMass]

/-- The minimum is the magnitude of the signed weighted boundary charge. -/
theorem calibrated_charge (q a : ℝ) :
    energy q (extension q a) (slope q a) = |q * a ^ 2| := by
  rw [minimum_energy, abs_mul, abs_of_nonneg (sq_nonneg a)]

/-- Restoring a single common target energy coefficient reproduces the helicity mass quantum. -/
theorem dimensional_mass (κ a c N δ : ℝ) :
    κ * energy (N + δ) (extension (N + δ) a) (slope (N + δ) a) / c ^ 2 =
      YMEP.Strand.strandMass (YMEP.HelicityMass.massQuantum κ a c) N δ := by
  rw [minimum_energy]
  unfold YMEP.Strand.strandMass YMEP.HelicityMass.massQuantum
  ring

/-- Binding is obtained by subtracting the two independently minimized actions. -/
theorem minimum_shift (κ a N δ : ℝ) :
    κ * (energy (N + δ) (extension (N + δ) a) (slope (N + δ) a) -
      energy N (extension N a) (slope N a)) =
      κ * a ^ 2 * (|N + δ| - |N|) := by
  rw [minimum_energy, minimum_energy]
  ring

/-- On a non-reversing positive branch, the derived binding shift is κa²δ. -/
theorem binding_shift {N δ : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ N + δ) (κ a : ℝ) :
    κ * (energy (N + δ) (extension (N + δ) a) (slope (N + δ) a) -
      energy N (extension N a) (slope N a)) = κ * a ^ 2 * δ := by
  rw [minimum_shift, abs_of_nonneg hq, abs_of_nonneg hN]
  ring

/-- The normal extension supplies the positive spectral modulus instead of assuming dispersion. -/
theorem response_squared (q : ℝ) :
    (energy q (extension q 1) (slope q 1)) ^ 2 = q ^ 2 := by
  rw [minimum_energy]
  simp

/-- The first-order loop label is retained as a genuine integer and a separate connection shift. -/
theorem mode_mass (m₀ : ℝ) (N : ℤ) (δ : ℝ) :
    m₀ * energy ((N : ℝ) + δ) (extension ((N : ℝ) + δ) 1)
      (slope ((N : ℝ) + δ) 1) = m₀ * |(N : ℝ) + δ| := by
  rw [minimum_energy]
  simp

/-- Opposite constituent charges retain positive energy in a two-channel state. -/
theorem paired_energy (N a : ℝ) :
    energy N (extension N a) (slope N a) +
      energy (-N) (extension (-N) a) (slope (-N) a) = 2 * |N| * a ^ 2 := by
  rw [minimum_energy, minimum_energy, abs_neg]
  ring

/-- For N≥0 this is the existing two-constituent breather rule. -/
theorem paired_mass {N : ℝ} (hN : 0 ≤ N) (m₀ : ℝ) :
    m₀ * (energy N (extension N 1) (slope N 1) +
      energy (-N) (extension (-N) 1) (slope (-N) 1)) = YMEP.Strand.charmMass m₀ N := by
  rw [paired_energy, abs_of_nonneg hN]
  unfold YMEP.Strand.charmMass
  ring

/-- The two-dimensional conformal metric and area weights cancel exactly. -/
theorem conformal_weight_cancel {scale : ℝ} (hscale : scale ≠ 0) (d : ℝ) :
    (d / scale ^ 2) * scale ^ 2 = d := by
  field_simp

/-- The extension itself yields the boundary transfer multiplier. -/
theorem transfer_ratio {a : ℝ} (ha : a ≠ 0) (q t : ℝ) :
    extension q a t / a = exp (-|q| * t) := by
  unfold extension
  field_simp

/-- Harmonic propagation composes by addition of the normal logarithmic coordinate. -/
theorem transfer_semigroup (q s t : ℝ) :
    extension q 1 (s + t) = extension q 1 s * extension q 1 t := by
  unfold extension
  rw [mul_add, Real.exp_add]
  ring

/-- The per-mode logarithmic cost is derived from harmonic propagation. -/
theorem transfer_cost (q t : ℝ) : -log (extension q 1 t) = |q| * t := by
  simp [extension, Real.log_exp]

/-- The ratio to the unit-winding cost removes the auxiliary propagation coordinate. -/
theorem relative_cost (q : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (-log (extension q 1 t)) / (-log (extension 1 1 t)) = |q| := by
  rw [transfer_cost, transfer_cost]
  norm_num
  field_simp

/-- The independent EP mass quantum calibrates a relative cost, with no new length or scale. -/
theorem mass_from_relative_cost (m₀ N δ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    m₀ * ((-log (extension (N + δ) 1 t)) / (-log (extension 1 1 t))) =
      YMEP.Strand.strandMass m₀ N δ := by
  rw [relative_cost _ ht]
  rfl

end YMEP.NormalDisk
