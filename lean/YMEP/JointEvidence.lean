import YMEP.CovChi2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Normalized marginalization of the shared scale and discrete assignments

RSSET provenance: Bridle et al., MNRAS 335 (2002), 1193–1200,
https://arxiv.org/abs/astro-ph/0112114 , section 2 and appendix.
Cargo: Gaussian square completion, its integral INCLUDING its determinant,
and the probability-mixture law. No cosmological data or magnitudes are used.
`r` and `ρ` are the manuscript's whitened residual and scale response.
The choice of a probability law on EP's allowed assignments is explicit.
-/

namespace YMEP.JointEvidence

open Real MeasureTheory Finset

noncomputable def precision {n : ℕ} (ρ : Fin n → ℝ) : ℝ :=
  1 + ∑ i, ρ i ^ 2

theorem precision_pos {n : ℕ} (ρ : Fin n → ℝ) : 0 < precision ρ := by
  have h : 0 ≤ ∑ i, ρ i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  unfold precision
  linarith

/-- A translated Gaussian integral; the normalization is evaluated, not assumed. -/
theorem shifted_gaussian_integral (a b : ℝ) :
    (∫ x : ℝ, exp (-a * (x - b) ^ 2)) = sqrt (π / a) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => exp (-a * x ^ 2)) b]
  exact integral_gaussian a

/-- Unit-variance Gaussian prior for the standardized common scale displacement. -/
noncomputable def scalePrior (x : ℝ) : ℝ := exp (-x ^ 2 / 2) / sqrt (2 * π)

theorem scalePrior_pos (x : ℝ) : 0 < scalePrior x := by
  unfold scalePrior
  positivity

theorem scalePrior_integrable : Integrable scalePrior := by
  have he : scalePrior = (fun x : ℝ => exp (-(1 / 2 : ℝ) * x ^ 2) / sqrt (2 * π)) := by
    funext x
    unfold scalePrior
    congr 2
    ring
  rw [he]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).div_const _

theorem scalePrior_normalized : (∫ x : ℝ, scalePrior x) = 1 := by
  unfold scalePrior
  rw [integral_div]
  have h : (∫ x : ℝ, exp (-x ^ 2 / 2)) = sqrt (2 * π) := by
    have he : (fun x : ℝ => exp (-x ^ 2 / 2)) = fun x : ℝ => exp (-(1 / 2 : ℝ) * x ^ 2) := by
      funext x
      congr 1
      ring
    rw [he, integral_gaussian]
    congr 1
    ring
  rw [h, div_self (by positivity : sqrt (2 * π) ≠ 0)]

/-- A measurement density written with positive Gaussian precision a=1/(2D).
This keeps all physical mass units in local means and variances. -/
noncomputable def measurementDensity (a μ y : ℝ) : ℝ :=
  exp (-a * (y - μ) ^ 2) / sqrt (π / a)

theorem measurementDensity_pos {a : ℝ} (ha : 0 < a) (μ y : ℝ) :
    0 < measurementDensity a μ y := by
  unfold measurementDensity
  positivity

theorem measurementDensity_integrable {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    Integrable (measurementDensity a μ) :=
  ((integrable_exp_neg_mul_sq ha).comp_sub_right μ).div_const _

theorem measurementDensity_normalized {a : ℝ} (ha : 0 < a) (μ : ℝ) :
    (∫ y : ℝ, measurementDensity a μ y) = 1 := by
  unfold measurementDensity
  rw [integral_div, shifted_gaussian_integral, div_self (by positivity : sqrt (π / a) ≠ 0)]

noncomputable def conditionalDensity {n : ℕ} (a μ v : Fin n → ℝ)
    (l : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i, measurementDensity (a i) (μ i + l * v i) (y i)

theorem conditionalDensity_pos {n : ℕ} (a μ v : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (l : ℝ) (y : Fin n → ℝ) :
    0 < conditionalDensity a μ v l y := by
  exact prod_pos fun i _ => measurementDensity_pos (ha i) _ _

theorem conditionalDensity_integrable {n : ℕ} (a μ v : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (l : ℝ) : Integrable (conditionalDensity a μ v l) := by
  exact Integrable.fintype_prod fun i => measurementDensity_integrable (ha i) _

theorem conditionalDensity_normalized {n : ℕ} (a μ v : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (l : ℝ) :
    (∫ y : Fin n → ℝ, conditionalDensity a μ v l y) = 1 := by
  unfold conditionalDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [measurementDensity_normalized (ha _)]
  simp

/-- Joint integrability is derived from positivity and conditional normalization;
it is not an extra Fubini assumption on the physical likelihood. -/
theorem scale_data_integrable {n : ℕ} (a μ v : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (fun z : ℝ × (Fin n → ℝ) => scalePrior z.1 * conditionalDensity a μ v z.1 z.2)
      (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × (Fin n → ℝ) =>
      scalePrior z.1 * conditionalDensity a μ v z.1 z.2) := by
    unfold scalePrior conditionalDensity measurementDensity
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun l =>
      (conditionalDensity_integrable a μ v ha l).const_mul (scalePrior l)
  · have he : (fun l : ℝ => ∫ y : Fin n → ℝ,
        ‖scalePrior l * conditionalDensity a μ v l y‖) = scalePrior := by
      funext l
      have hn : ∀ y : Fin n → ℝ, ‖scalePrior l * conditionalDensity a μ v l y‖ =
          scalePrior l * conditionalDensity a μ v l y := by
        intro y
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (scalePrior_pos l)
          (conditionalDensity_pos a μ v ha l y))]
      simp_rw [hn]
      rw [integral_const_mul, conditionalDensity_normalized a μ v ha l, mul_one]
    rw [he]
    exact scalePrior_integrable

noncomputable def predictiveDensity {n : ℕ} (a μ v : Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ l : ℝ, scalePrior l * conditionalDensity a μ v l y

/-- The shared-scale predictive density integrates to one over the COMPLETE
data space, in any finite dimension (in particular all twelve mass rows). -/
theorem predictiveDensity_normalized {n : ℕ} (a μ v : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) : (∫ y : Fin n → ℝ, predictiveDensity a μ v y) = 1 := by
  unfold predictiveDensity
  rw [← integral_integral_swap (scale_data_integrable a μ v ha)]
  simp_rw [integral_const_mul, conditionalDensity_normalized a μ v ha, mul_one]
  exact scalePrior_normalized

theorem predictiveDensity_integrable {n : ℕ} (a μ v : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) : Integrable (predictiveDensity a μ v) := by
  exact (scale_data_integrable a μ v ha).integral_prod_right

noncomputable def measurementNormalizer {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ i, (sqrt (π / a i))⁻¹

theorem conditionalDensity_exponent {n : ℕ} (a μ v : Fin n → ℝ) (l : ℝ)
    (y : Fin n → ℝ) : conditionalDensity a μ v l y =
      measurementNormalizer a * exp (-(∑ i, a i * (y i - (μ i + l * v i)) ^ 2)) := by
  unfold conditionalDensity measurementDensity measurementNormalizer
  simp_rw [div_eq_mul_inv]
  rw [prod_mul_distrib, ← exp_sum]
  simp_rw [neg_mul, sum_neg_distrib]
  ring

noncomputable def whitenedResidual {n : ℕ} (a μ : Fin n → ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ := fun i => sqrt (2 * a i) * (y i - μ i)
noncomputable def whitenedResponse {n : ℕ} (a v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => sqrt (2 * a i) * v i

theorem scale_data_exponent {n : ℕ} (a μ v : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (l : ℝ) (y : Fin n → ℝ) :
    scalePrior l * conditionalDensity a μ v l y = measurementNormalizer a *
      (exp (-YMEP.CovChi2.Fp (whitenedResidual a μ y) (whitenedResponse a v) l / 2) /
       sqrt (2 * π)) := by
  have he : YMEP.CovChi2.Fp (whitenedResidual a μ y) (whitenedResponse a v) l =
      2 * (∑ i, a i * (y i - (μ i + l * v i)) ^ 2) + l ^ 2 := by
    unfold YMEP.CovChi2.Fp whitenedResidual whitenedResponse
    have hs : ∀ i, (sqrt (2 * a i) * (y i - μ i) - l * (sqrt (2 * a i) * v i)) ^ 2 =
        2 * (a i * (y i - (μ i + l * v i)) ^ 2) := by
      intro i
      calc _ = (sqrt (2 * a i)) ^ 2 * (y i - (μ i + l * v i)) ^ 2 := by ring
        _ = _ := by rw [sq_sqrt (mul_nonneg (by norm_num) (ha i).le)]; ring
    simp_rw [hs]
    rw [← mul_sum]
  rw [conditionalDensity_exponent, he]
  unfold scalePrior
  have hx : -(2 * (∑ i, a i * (y i - (μ i + l * v i)) ^ 2) + l ^ 2) / 2 =
      -l ^ 2 / 2 + -(∑ i, a i * (y i - (μ i + l * v i)) ^ 2) := by ring
  rw [hx, exp_add]
  ring

/-- Likelihood exponent after integrating the normalized common-scale prior.
Independent measurement-density normalizers are supplied by `jointEvidence`. -/
noncomputable def marginalCore {n : ℕ} (r ρ : Fin n → ℝ) : ℝ :=
  ∫ l : ℝ, exp (-YMEP.CovChi2.Fp r ρ l / 2) / sqrt (2 * π)

theorem gaussian_marginal {n : ℕ} (r ρ : Fin n → ℝ) :
    marginalCore r ρ = exp (-YMEP.CovChi2.chi2 r ρ / 2) / sqrt (precision ρ) := by
  let A := precision ρ
  let B := ∑ i, ρ i * r i
  have hA : 0 < A := precision_pos ρ
  have he : ∀ l : ℝ, exp (-YMEP.CovChi2.Fp r ρ l / 2) =
      exp (-YMEP.CovChi2.chi2 r ρ / 2) * exp (-(A / 2) * (l - B / A) ^ 2) := by
    intro l
    rw [YMEP.CovChi2.Fp_eq, ← exp_add]
    congr 1
    dsimp [A, B, precision]
    ring
  unfold marginalCore
  simp_rw [he]
  rw [integral_div, integral_const_mul, shifted_gaussian_integral]
  have hroot : sqrt (π / (A / 2)) = sqrt (2 * π) / sqrt A := by
    rw [← sqrt_div (by positivity : (0 : ℝ) ≤ 2 * π)]
    congr 1
    field_simp
  rw [hroot]
  change _ = _ / sqrt A
  field_simp

/-- The fully normalized density and the analytically evaluated exponent are
the same object. Thus the product measurement normalizers cannot be omitted. -/
theorem predictiveDensity_formula {n : ℕ} (a μ v : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (y : Fin n → ℝ) : predictiveDensity a μ v y =
      measurementNormalizer a *
        (exp (-YMEP.CovChi2.chi2 (whitenedResidual a μ y) (whitenedResponse a v) / 2) /
         sqrt (precision (whitenedResponse a v))) := by
  unfold predictiveDensity
  simp_rw [scale_data_exponent a μ v ha]
  rw [integral_const_mul]
  exact congrArg (fun x => measurementNormalizer a * x)
    (gaussian_marginal (whitenedResidual a μ y) (whitenedResponse a v))

theorem predictiveDensity_nonneg {n : ℕ} (a μ v : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (y : Fin n → ℝ) : 0 ≤ predictiveDensity a μ v y := by
  apply integral_nonneg
  intro l
  exact (mul_pos (scalePrior_pos l) (conditionalDensity_pos a μ v ha l y)).le

theorem measurementNormalizer_pos {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    0 < measurementNormalizer a := by
  apply prod_pos
  intro i _
  exact inv_pos.mpr (sqrt_pos.mpr (div_pos pi_pos (ha i)))

theorem predictiveDensity_le_normalizer {n : ℕ} (a μ v : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (y : Fin n → ℝ) :
    predictiveDensity a μ v y ≤ measurementNormalizer a := by
  rw [predictiveDensity_formula a μ v ha y]
  have hchi : 0 ≤ YMEP.CovChi2.chi2 (whitenedResidual a μ y) (whitenedResponse a v) := by
    rw [YMEP.CovChi2.chi2_eq_Fp_opt]
    unfold YMEP.CovChi2.Fp
    exact add_nonneg (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  have hprec : 1 ≤ precision (whitenedResponse a v) := by
    unfold precision
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)
  have hs : 1 ≤ sqrt (precision (whitenedResponse a v)) := by
    simpa using sqrt_le_sqrt hprec
  have he : exp (-YMEP.CovChi2.chi2 (whitenedResidual a μ y) (whitenedResponse a v) / 2) ≤ 1 :=
    exp_le_one_iff.mpr (by linarith)
  have hb : exp (-YMEP.CovChi2.chi2 (whitenedResidual a μ y) (whitenedResponse a v) / 2) /
      sqrt (precision (whitenedResponse a v)) ≤ 1 := by
    apply (div_le_iff₀ (sqrt_pos.mpr (precision_pos _))).mpr
    linarith
  simpa using mul_le_mul_of_nonneg_left hb (measurementNormalizer_pos a ha).le

/-- The normalized joint density at the observed masses, summed over all
specified alternatives. `normalizer` is the product of measurement-density
normalizers; `p` is a normalized prior, never the ML assignment selector. -/
noncomputable def jointEvidence {α : Type*} [Fintype α] {n : ℕ}
    (p : α → ℝ) (normalizer : α → ℝ) (r ρ : α → Fin n → ℝ) : ℝ :=
  ∑ a, p a * normalizer a * marginalCore (r a) (ρ a)

theorem jointEvidence_formula {α : Type*} [Fintype α] {n : ℕ}
    (p normalizer : α → ℝ) (r ρ : α → Fin n → ℝ) :
    jointEvidence p normalizer r ρ =
      ∑ a, p a * normalizer a *
        (exp (-YMEP.CovChi2.chi2 (r a) (ρ a) / 2) / sqrt (precision (ρ a))) := by
  simp only [jointEvidence, gaussian_marginal]

/-- Mixtures preserve normalization. This includes any finite set of complete
integer and structural assignments, with the common scale already integrated. -/
theorem mixture_normalized {α β : Type*} [Fintype α] [MeasureSpace β]
    (p : α → ℝ) (L : α → β → ℝ) (hp : ∑ a, p a = 1)
    (hL : ∀ a, Integrable (L a)) (hunit : ∀ a, ∫ y : β, L a y = 1) :
    (∫ y : β, ∑ a, p a * L a y) = 1 := by
  rw [integral_finsetSum _ (fun a _ => (hL a).const_mul (p a))]
  simp_rw [integral_const_mul, hunit, mul_one]
  exact hp

/-- Normalized joint evidence over complete assignment and sector alternatives,
with the one shared scale integrated for each alternative. -/
theorem assignment_predictive_normalized {α : Type*} [Fintype α] {n : ℕ}
    (p : α → ℝ) (a μ v : α → Fin n → ℝ)
    (hp : ∑ j, p j = 1) (ha : ∀ j i, 0 < a j i) :
    (∫ y : Fin n → ℝ, ∑ j, p j * predictiveDensity (a j) (μ j) (v j) y) = 1 := by
  apply mixture_normalized p _ hp
  · intro j
    exact predictiveDensity_integrable (a j) (μ j) (v j) (ha j)
  · intro j
    exact predictiveDensity_normalized (a j) (μ j) (v j) (ha j)

/-- A probability law on complete alternatives, including integer, endpoint,
and sector choices. This separates prior specification from ML selection. -/
structure AssignmentPrior (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  normalized : ∑ j, weight j = 1

noncomputable def normalizedEvidence {α : Type*} [Fintype α] {n : ℕ}
    (p : AssignmentPrior α) (a μ v : α → Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ j, p.weight j * predictiveDensity (a j) (μ j) (v j) y

theorem normalizedEvidence_nonneg {α : Type*} [Fintype α] {n : ℕ}
    (p : AssignmentPrior α) (a μ v : α → Fin n → ℝ) (ha : ∀ j i, 0 < a j i)
    (y : Fin n → ℝ) : 0 ≤ normalizedEvidence p a μ v y := by
  apply sum_nonneg
  intro j _
  apply mul_nonneg (p.nonneg j)
  apply integral_nonneg
  intro l
  exact (mul_pos (scalePrior_pos l) (conditionalDensity_pos _ _ _ (ha j) l y)).le

theorem normalizedEvidence_integrable {α : Type*} [Fintype α] {n : ℕ}
    (p : AssignmentPrior α) (a μ v : α → Fin n → ℝ) (ha : ∀ j i, 0 < a j i) :
    Integrable (normalizedEvidence p a μ v) := by
  exact integrable_finsetSum _ fun j _ =>
    (predictiveDensity_integrable _ _ _ (ha j)).const_mul (p.weight j)

theorem normalizedEvidence_integral_one {α : Type*} [Fintype α] {n : ℕ}
    (p : AssignmentPrior α) (a μ v : α → Fin n → ℝ) (ha : ∀ j i, 0 < a j i) :
    (∫ y : Fin n → ℝ, normalizedEvidence p a μ v y) = 1 :=
  assignment_predictive_normalized p.weight a μ v p.normalized ha

theorem normalizedEvidence_formula {α : Type*} [Fintype α] {n : ℕ}
    (p : AssignmentPrior α) (a μ v : α → Fin n → ℝ) (ha : ∀ j i, 0 < a j i)
    (y : Fin n → ℝ) : normalizedEvidence p a μ v y =
      ∑ j, p.weight j * measurementNormalizer (a j) *
        (exp (-YMEP.CovChi2.chi2 (whitenedResidual (a j) (μ j) y)
          (whitenedResponse (a j) (v j)) / 2) /
         sqrt (precision (whitenedResponse (a j) (v j)))) := by
  unfold normalizedEvidence
  simp_rw [predictiveDensity_formula _ _ _ (ha _), mul_assoc]

/-- Explicit assignment averaging: selecting one of M equally likely complete
assignments contributes 1/M, rather than an invented continuous-parameter count. -/
theorem uniform_assignment_average {α : Type*} [Fintype α] (L : α → ℝ) :
    (∑ a, (1 / (Fintype.card α : ℝ)) * L a) =
      (∑ a, L a) / (Fintype.card α : ℝ) := by
  rw [← mul_sum]
  ring

theorem mixture_le_best {α : Type*} [Fintype α]
    (p L : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hunit : ∑ a, p a = 1)
    (bound : ℝ) (hbound : ∀ a, L a ≤ bound) :
    (∑ a, p a * L a) ≤ bound := by
  calc (∑ a, p a * L a) ≤ ∑ a, p a * bound :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (hp a)
    _ = bound := by rw [← sum_mul, hunit, one_mul]

end YMEP.JointEvidence
