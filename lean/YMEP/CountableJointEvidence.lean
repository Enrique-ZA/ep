import YMEP.JointEvidence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Evidence over all allowed integer assignments

The probability-mixture invariant in Bridle et al. and MacKay's model
comparison framework extends to a countable assignment space. This removes
any need to truncate the positive odd winding labels to a data-chosen window.
Reference: https://www.inference.org.uk/mackay/itprnn/ps/343.355.pdf .
Only normalized probability weights and integrable conditional densities are
transferred. Their physical choice remains an explicit argument.
-/

namespace YMEP.JointEvidence

open Real MeasureTheory

structure CountableAssignmentPrior (α : Type*) where
  weight : α → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  probability : HasSum weight 1

noncomputable def countableEvidence {α : Type*} [Countable α] {n : ℕ}
    (p : CountableAssignmentPrior α) (a μ v : α → Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑' j, p.weight j * predictiveDensity (a j) (μ j) (v j) y

/-- Absolute integrals sum to one, so the countable integral exchange is
derived from the normalized prior and likelihoods. No search cutoff is used. -/
theorem countableEvidence_integral_one {α : Type*} [Countable α] {n : ℕ}
    (p : CountableAssignmentPrior α) (a μ v : α → Fin n → ℝ) (ha : ∀ j i, 0 < a j i) :
    (∫ y : Fin n → ℝ, countableEvidence p a μ v y) = 1 := by
  have hL : ∀ j, Integrable (fun y => p.weight j * predictiveDensity (a j) (μ j) (v j) y) :=
    fun j => (predictiveDensity_integrable _ _ _ (ha j)).const_mul _
  have hn : ∀ j, (∫ y : Fin n → ℝ, ‖p.weight j * predictiveDensity (a j) (μ j) (v j) y‖) =
      p.weight j := by
    intro j
    have he : ∀ y, ‖p.weight j * predictiveDensity (a j) (μ j) (v j) y‖ =
        p.weight j * predictiveDensity (a j) (μ j) (v j) y := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (p.nonneg j)
        (predictiveDensity_nonneg _ _ _ (ha j) y))]
    simp_rw [he]
    rw [integral_const_mul, predictiveDensity_normalized _ _ _ (ha j), mul_one]
  have hs : Summable (fun j => ∫ y : Fin n → ℝ,
      ‖p.weight j * predictiveDensity (a j) (μ j) (v j) y‖) := by
    simp_rw [hn]
    exact p.probability.summable
  unfold countableEvidence
  rw [← integral_tsum_of_summable_integral_norm hL hs]
  simp_rw [integral_const_mul, predictiveDensity_normalized _ _ _ (ha _), mul_one]
  exact p.probability.tsum_eq

/-- With the same experimental variances for every assignment, the likelihood
normalizer is common. Every countable assignment sum then converges at EVERY
observed data vector, not just almost everywhere. -/
theorem countableEvidence_summable {α : Type*} [Countable α] {n : ℕ}
    (p : CountableAssignmentPrior α) (a : Fin n → ℝ) (μ v : α → Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (y : Fin n → ℝ) :
    Summable (fun j => p.weight j * predictiveDensity a (μ j) (v j) y) := by
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (p.nonneg j) (predictiveDensity_nonneg _ _ _ ha y))
    (fun j => mul_le_mul_of_nonneg_left (predictiveDensity_le_normalizer _ _ _ ha y) (p.nonneg j))
  exact p.probability.summable.mul_right _

theorem countableEvidence_nonneg {α : Type*} [Countable α] {n : ℕ}
    (p : CountableAssignmentPrior α) (a μ v : α → Fin n → ℝ) (ha : ∀ j i, 0 < a j i)
    (y : Fin n → ℝ) : 0 ≤ countableEvidence p a μ v y := by
  exact tsum_nonneg fun j => mul_nonneg (p.nonneg j)
    (predictiveDensity_nonneg _ _ _ (ha j) y)

end YMEP.JointEvidence
