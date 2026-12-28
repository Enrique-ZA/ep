import YMEP.NormalDiskEnergy
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Sharp shifted energy at fixed framing degree

Sources: Hyder–Martinazzi https://arxiv.org/html/2405.18037v2, §2 and Lemma 5.1;
Colbois–Provenzano–Savo https://arxiv.org/html/2201.11100, Theorem 33.
The analytic Fourier/degree identities are cited in the manuscript; here their
countable moment consequence and an attained witness are kernel checked.
The disk extends the longitudinal framing phase, not a spatial meridian.
-/
namespace YMEP.FramingMinimum

/-- Normalized Fourier weights of a unit-modulus trace have unit sum and degree N.
Finite shifted action is included; no finite Fourier support is required. -/
structure Spectrum (N : ℤ) (δ : ℝ) where
  weight : ℤ → ℝ
  nonnegative : ∀ k, 0 ≤ weight k
  normalized : HasSum weight 1
  degree : HasSum (fun k : ℤ => (k : ℝ) * weight k) (N : ℝ)
  finite_cost : Summable (fun k : ℤ => |(k : ℝ) + δ| * weight k)

noncomputable def cost {N : ℤ} {δ : ℝ} (s : Spectrum N δ) : ℝ :=
  ∑' k : ℤ, |(k : ℝ) + δ| * s.weight k

/-- The fixed-degree bound holds in the larger normalized-moment class, hence
also for the circle-valued framing traces represented by such spectra. -/
theorem lower_bound {N : ℤ} {δ : ℝ} (s : Spectrum N δ) :
    |(N : ℝ) + δ| ≤ cost s := by
  have hm : HasSum (fun k : ℤ => ((k : ℝ) + δ) * s.weight k) ((N : ℝ) + δ) := by
    convert s.degree.add (s.normalized.mul_left δ) using 1
    · ext k; ring
    · ring
  have hb := hm.norm_le_of_bounded s.finite_cost.hasSum (fun k : ℤ => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.nonnegative k)])
  simpa only [Real.norm_eq_abs, cost] using hb

noncomputable def singleWeight (N k : ℤ) : ℝ := if k = N then 1 else 0

/-- The witness is the actual Fourier support of exp(i N θ). -/
noncomputable def single (N : ℤ) (δ : ℝ) : Spectrum N δ where
  weight := singleWeight N
  nonnegative := by intro k; unfold singleWeight; split <;> norm_num
  normalized := by
    change HasSum (fun k : ℤ => if k = N then (1 : ℝ) else 0) 1
    exact hasSum_ite_eq N 1
  degree := by
    convert (hasSum_ite_eq N (N : ℝ)) using 1
    ext k
    by_cases h : k = N <;> simp [singleWeight, h]
  finite_cost := by
    convert (hasSum_ite_eq N |(N : ℝ) + δ|).summable using 1
    ext k
    by_cases h : k = N <;> simp [singleWeight, h]

theorem single_cost (N : ℤ) (δ : ℝ) : cost (single N δ) = |(N : ℝ) + δ| := by
  simp [cost, single, singleWeight, mul_ite]

/-- Explicit attainment in every signed integer sector and every real holonomy. -/
theorem attained (N : ℤ) (δ : ℝ) :
    ∃ s : Spectrum N δ, cost s = |(N : ℝ) + δ| ∧ ∀ t : Spectrum N δ, cost s ≤ cost t := by
  exact ⟨single N δ, single_cost N δ, fun t => by rw [single_cost]; exact lower_bound t⟩

/-- The sharp bound and witness use the independently supplied positive mass quantum. -/
theorem minimum_mass {m₀ : ℝ} (hm : 0 ≤ m₀) (N : ℤ) (δ : ℝ) :
    m₀ * cost (single N δ) = m₀ * |(N : ℝ) + δ| ∧
      ∀ s : Spectrum N δ, m₀ * |(N : ℝ) + δ| ≤ m₀ * cost s := by
  exact ⟨congrArg (fun x => m₀ * x) (single_cost N δ),
    fun s => mul_le_mul_of_nonneg_left (lower_bound s) hm⟩

end YMEP.FramingMinimum
