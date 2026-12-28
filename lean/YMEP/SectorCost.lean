import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Local diagonal heat-kernel sector cost

The scalar proofs below are copied from the positive-Casimir portion of
`YMLean/Phase4/SectorPositivity.lean`; only the namespace and documentation change.
No transfer-matrix domination or interacting-kernel result is needed here.
The additional sector-maximum statement takes the Casimir minimum as a hypothesis.
-/

namespace YMEP.SectorCost

theorem rc_lt_one {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) : Real.exp (-C / (2 * β)) < 1 := by
  have h : -C / (2 * β) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have h0 : Real.exp (-C / (2 * β)) < Real.exp 0 := Real.exp_lt_exp.2 h
  simpa using h0

/-- Direct heat-kernel cost: `−log r_c = C₂(R_min,c)/(2β)`, with no domination step. -/
theorem neg_log_rc (C β : ℝ) : -Real.log (Real.exp (-C / (2 * β))) = C / (2 * β) := by
  rw [Real.log_exp]; ring

theorem sigma_pos {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) : 0 < C / (2 * β) := by positivity

/-- strictness: `r_c = 1` forces `C₂(R_min,c) = 0`. -/
theorem rc_eq_one_iff {C β : ℝ} (hβ : 0 < β) : Real.exp (-C / (2 * β)) = 1 ↔ C = 0 := by
  rw [Real.exp_eq_one_iff, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exfalso; have : 0 < 2 * β := by positivity
      linarith
  · intro h; left; rw [h]; ring

/-- `r(β)` is increasing in `β` (`dr/dβ ≥ 0`) for `C₂ ≥ 0`: the ratio is one kernel at two
scales, monotone between them. -/
theorem rc_mono {C β β' : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hle : β ≤ β') :
    Real.exp (-C / (2 * β)) ≤ Real.exp (-C / (2 * β')) := by
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

/-- A representation attaining the least Casimir gives the largest diagonal sector weight. -/
theorem sector_weight_max {ι : Type*} (C : ι → ℝ) (i₀ : ι) {β : ℝ}
    (hβ : 0 < β) (hmin : ∀ i, C i₀ ≤ C i) :
    ∀ i, Real.exp (-C i / (2 * β)) ≤ Real.exp (-C i₀ / (2 * β)) := by
  intro i
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (hmin i)) (by positivity)

/-- Additive signed cost, converted with mass per unit cost, gives the strand rule. -/
theorem mass_from_signed_cost (m₀ N δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (m₀ / σ) * |σ * (N + δ)| = m₀ * |N + δ| := by
  rw [abs_mul, abs_of_pos hσ]
  field_simp

end YMEP.SectorCost
