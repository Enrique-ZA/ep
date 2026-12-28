import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Exact reduction of the strand's elastic twist variables

RSSET source: Bergou, Wardetzky, Robinson, Audoly, Grinspun (2008),
Discrete Elastic Rods, https://www.cs.columbia.edu/cg/pdfs/143-rods.pdf .
Cargo: material angle relative to parallel transport, additive connection,
quadratic twist energy. Here the weights are EP's local elastic weights.
The nonlinear pinning energy is retained explicitly during elimination.
-/

namespace YMEP.TwistReduction

open Real Finset

noncomputable def compliance {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ i, 1 / w i
noncomputable def energy {n : ℕ} (w v : Fin n → ℝ) : ℝ := ∑ i, w i * v i ^ 2
noncomputable def relaxed {n : ℕ} (w : Fin n → ℝ) (Q : ℝ) (i : Fin n) : ℝ :=
  Q / (compliance w * w i)

theorem completion {n : ℕ} (w v : Fin n → ℝ) (Q : ℝ)
    (hw : ∀ i, w i ≠ 0) (hR : compliance w ≠ 0) (hQ : ∑ i, v i = Q) :
    energy w v = Q ^ 2 / compliance w +
      ∑ i, w i * (v i - relaxed w Q i) ^ 2 := by
  have he : ∀ i, w i * (v i - relaxed w Q i) ^ 2 =
      w i * v i ^ 2 - (2 * Q / compliance w) * v i +
      (Q ^ 2 / (compliance w) ^ 2) * (1 / w i) := by
    intro i
    unfold relaxed
    field_simp [hw i, hR]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hQ]
  change _ = _ + (_ - _ + _ * compliance w)
  unfold energy
  field_simp
; ring

theorem lower_bound {n : ℕ} (w v : Fin n → ℝ) (Q : ℝ)
    (hw : ∀ i, 0 < w i) (hR : 0 < compliance w) (hQ : ∑ i, v i = Q) :
    Q ^ 2 / compliance w ≤ energy w v := by
  rw [completion w v Q (fun i => (hw i).ne') hR.ne' hQ]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))

theorem relaxed_charge {n : ℕ} (w : Fin n → ℝ) (Q : ℝ)
    (hR : compliance w ≠ 0) : ∑ i, relaxed w Q i = Q := by
  have he : ∀ i, relaxed w Q i = Q / compliance w * (1 / w i) := by
    intro i
    unfold relaxed
    ring
  simp_rw [he]
  rw [← mul_sum]
  change Q / compliance w * compliance w = Q
  exact div_mul_cancel₀ Q hR

theorem attained {n : ℕ} (w : Fin n → ℝ) (Q : ℝ)
    (hw : ∀ i, w i ≠ 0) (hR : compliance w ≠ 0) :
    energy w (relaxed w Q) = Q ^ 2 / compliance w := by
  rw [completion w (relaxed w Q) Q hw hR (relaxed_charge w Q hR)]
  simp

/-- An edge angle is measured relative to parallel transport in the material
frame. The sign of the connection is fixed by the sum `d+a`. -/
noncomputable def covariantIncrement {n : ℕ} (d a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => d i + a i

theorem total_covariant_charge {n : ℕ} (d a : Fin n → ℝ) (N : ℤ)
    (hdegree : ∑ i, d i = 2 * π * N) :
    (∑ i, covariantIncrement d a i) =
      2 * π * ((N : ℝ) + (∑ i, a i) / (2 * π)) := by
  simp only [covariantIncrement, sum_add_distrib, hdegree]
  field_simp [Real.pi_ne_zero]


/-- Local frame changes cancel between material angle and connection. -/
theorem gauge_invariant {n : ℕ} (d a χ : Fin n → ℝ) :
    covariantIncrement (fun i => d i + χ i) (fun i => a i - χ i) =
      covariantIncrement d a := by
  funext i
  simp [covariantIncrement]

/-- A periodic frame change has zero total increment, preserving the cycle
connection. This is the additive holonomy invariant needed in the reduction. -/
theorem cycle_connection_invariant {n : ℕ} (a χ : Fin n → ℝ)
    (hχ : ∑ i, χ i = 0) : (∑ i, (a i - χ i)) = ∑ i, a i := by
  rw [sum_sub_distrib, hχ, sub_zero]

/-- Eliminating elastic twist does not discard the periodic substrate term. -/
theorem pinned_completion {n : ℕ} (w v θ K : Fin n → ℝ) (Q : ℝ)
    (hw : ∀ i, w i ≠ 0) (hR : compliance w ≠ 0) (hQ : ∑ i, v i = Q) :
    energy w v + (∑ i, K i * (1 - cos (θ i))) =
      Q ^ 2 / compliance w +
        ((∑ i, w i * (v i - relaxed w Q i) ^ 2) +
         (∑ i, K i * (1 - cos (θ i)))) := by
  rw [completion w v Q hw hR hQ]
  ring

theorem pinned_lower_bound {n : ℕ} (w v θ K : Fin n → ℝ) (Q : ℝ)
    (hw : ∀ i, 0 < w i) (hK : ∀ i, 0 ≤ K i)
    (hR : 0 < compliance w) (hQ : ∑ i, v i = Q) :
    Q ^ 2 / compliance w ≤ energy w v + ∑ i, K i * (1 - cos (θ i)) := by
  apply (lower_bound w v Q hw hR hQ).trans
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hK i) (sub_nonneg.mpr (cos_le_one _))

end YMEP.TwistReduction
