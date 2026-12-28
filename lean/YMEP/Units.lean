import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import YMEP.StrandMass
import YMEP.TopologicalDefect

/-!
# YMEP.Units — invariance of dimensionless quantities under change of units

Statements proved: `ratio_scale_invariant` (`(λm)/(λm₀) = m/m₀`); `strandMass_homogeneous`, `strandMass_div_m0_scale`
(`strandMass (λ m₀) N δ / (λ m₀) = strandMass m₀ N δ / m₀`); `monomial_invariant` (`(λm)^a (λm₀)^{−a} = m^a m₀^{−a}`);
`dim_ratio_mass` (the `Dim` of `m/m₀` is `0`); `polygon_ratio_scale_invariant` (`P_n(λr)/(2λr) = P_n(r)/(2r)`);
`polygon_ratio_tendsto` (`P_n(r)/(2r) → π` for every `r > 0`).
-/

namespace YMEP.Units

open Real Filter Topology

/-! ## Mass-unit scaling -/

theorem ratio_scale_invariant {lam m m0 : ℝ} (hl : lam ≠ 0) (_ : m0 ≠ 0) :
    (lam * m) / (lam * m0) = m / m0 := by
  rw [mul_div_mul_left _ _ hl]

theorem strandMass_homogeneous {lam : ℝ} (_hl : 0 < lam) (m0 N d : ℝ) :
    YMEP.Strand.strandMass (lam * m0) N d = lam * YMEP.Strand.strandMass m0 N d := by
  unfold YMEP.Strand.strandMass; ring

theorem strandMass_div_m0_scale {lam : ℝ} (hl : 0 < lam) {m0 : ℝ} (_h0 : m0 ≠ 0) (N d : ℝ) :
    YMEP.Strand.strandMass (lam * m0) N d / (lam * m0) = YMEP.Strand.strandMass m0 N d / m0 := by
  rw [strandMass_homogeneous hl, mul_div_mul_left _ _ hl.ne']

/-- a monomial `m^a · m0^{−a}` is invariant under `m, m0 ↦ λ m, λ m0`. -/
theorem monomial_invariant {lam m m0 : ℝ} (hl : 0 < lam) (hm : 0 < m) (h0 : 0 < m0) (a : ℤ) :
    (lam * m) ^ a * (lam * m0) ^ (-a) = m ^ a * m0 ^ (-a) := by
  rw [mul_zpow, mul_zpow, zpow_neg, zpow_neg]
  have : lam ^ a ≠ 0 := zpow_ne_zero a hl.ne'
  field_simp

/-- dimension of `m/m₀` (mass exponents cancel). -/
theorem dim_ratio_mass : YMEP.TopologicalDefect.dMass - YMEP.TopologicalDefect.dMass
    = YMEP.TopologicalDefect.dNone := by decide

/-! ## π is scale-invariant -/

/-- perimeter of the regular `n`-gon inscribed in a circle of radius `r`. -/
noncomputable def polyPerimeter (n : ℕ) (r : ℝ) : ℝ := 2 * n * r * sin (π / n)

theorem polygon_ratio_eq (n : ℕ) {r : ℝ} (hr : 0 < r) : polyPerimeter n r / (2 * r) = n * sin (π / n) := by
  unfold polyPerimeter; field_simp

theorem polygon_ratio_scale_invariant (n : ℕ) {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) :
    polyPerimeter n (lam * r) / (2 * (lam * r)) = polyPerimeter n r / (2 * r) := by
  rw [polygon_ratio_eq n (mul_pos hl hr), polygon_ratio_eq n hr]

theorem polygon_ratio_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => polyPerimeter n r / (2 * r)) atTop (𝓝 π) := by
  simp_rw [polygon_ratio_eq _ hr]
  have h1 : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat π, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_pos pi_pos (by exact_mod_cast hn)).ne'
  have h2 := Real.tendsto_sin_div_nhdsNE_zero.comp h1
  have h3 := h2.const_mul π
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp]
  field_simp

end YMEP.Units
