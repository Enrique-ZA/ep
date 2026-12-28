import YMEP.HeatKernelBridge
import YMEP.MeshIntegers
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# YMEP.AlphaStructure — the per-plaquette ratio `= α`: what Lean establishes

Statements proved:
* `exists_unique_beta`: for `C > 0` the charge-`C` heat-kernel ratio `β ↦ exp(−C/(2β))` is a bijection from `β > 0` onto `(0,1)`; hence "ratio `= α`" fixes `β` uniquely for every `α ∈ (0,1)`
  (the identification loses no information; it is a reparametrisation of `α`);
* `wyler_bounds`, `wyler_gap`, `wyler_relative_gap`: the Wyler form `y⁴ = (8/9)⁴ · 1920 · π^D` with `D = meshReadouts.bond = 11` has `y ∈ (137.036082, 137.036083)`, differs from `137.035999084`
  by more than `8×10⁻⁵` (relative `6.0×10⁻⁷`), and `1920 = 2⁴·5!`.
-/

namespace YMEP.AlphaStructure

open Real

/-- for `C > 0`, the ratio `exp(−C/(2β))` maps `β > 0` bijectively onto `(0, 1)`. -/
theorem exists_unique_beta {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! β : ℝ, 0 < β ∧ YMEP.HeatKernel.rc C β = α := by
  have hl : 0 < -Real.log α := by linarith [Real.log_neg hα0 hα1]
  refine ⟨YMEP.HeatKernel.betaAlpha C α, ⟨?_, YMEP.HeatKernel.rc_betaAlpha hC hα0 hα1⟩, ?_⟩
  · unfold YMEP.HeatKernel.betaAlpha; positivity
  · rintro β ⟨hβ, hrc⟩
    have hβ' : 0 < YMEP.HeatKernel.betaAlpha C α := by unfold YMEP.HeatKernel.betaAlpha; positivity
    exact YMEP.HeatKernel.rc_injective_beta hC hβ hβ' (by rw [hrc, YMEP.HeatKernel.rc_betaAlpha hC hα0 hα1])

/-- `1920 = 2⁴ · 5!`. -/
theorem k1920 : (1920 : ℕ) = 2 ^ 4 * Nat.factorial 5 := by decide

/-- the Wyler constant `K = (8/9)⁴ · 1920 · π^D`, `D = meshReadouts.bond`. -/
noncomputable def wylerK : ℝ := (8 / 9 : ℝ) ^ 4 * 1920 * π ^ YMEP.MeshInt.meshReadouts.bond

theorem wylerK_eq : wylerK = (8 / 9 : ℝ) ^ 4 * 1920 * π ^ 11 := rfl

/-- any positive fourth root `y` of `K` (the Wyler reciprocal coupling `(8/9)·1920^{1/4}·π^{11/4}`) lies in `(137.036082, 137.036083)`. -/
theorem wyler_bounds {y : ℝ} (hy : 0 < y) (h : y ^ 4 = wylerK) : 137.036082 < y ∧ y < 137.036083 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  rw [wylerK_eq] at h
  constructor
  · by_contra hc
    push Not at hc
    have h1 : y ^ 4 ≤ (137.036082 : ℝ) ^ 4 := pow_le_pow_left₀ hy.le hc 4
    have h2 : (3.14159265358979323846 : ℝ) ^ 11 < π ^ 11 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
    have h3 : (137.036082 : ℝ) ^ 4 < (8 / 9 : ℝ) ^ 4 * 1920 * (3.14159265358979323846 : ℝ) ^ 11 := by norm_num
    nlinarith [h1, h2, h3]
  · by_contra hc
    push Not at hc
    have h1 : (137.036083 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
    have h2 : π ^ 11 < (3.14159265358979323847 : ℝ) ^ 11 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
    have h3 : (8 / 9 : ℝ) ^ 4 * 1920 * (3.14159265358979323847 : ℝ) ^ 11 < (137.036083 : ℝ) ^ 4 := by norm_num
    nlinarith [h1, h2, h3]

/-- the Wyler reciprocal coupling differs from EP's input by more than `8×10⁻⁵`. -/
theorem wyler_gap {y : ℝ} (hy : 0 < y) (h : y ^ 4 = wylerK) : 8e-5 < |y - 137.035999084| := by
  have := (wyler_bounds hy h).1
  rw [abs_of_pos (by linarith)]
  linarith

/-- relative gap `≈ 6.08×10⁻⁷` (the "0.61 ppm" of the retrieved literature). -/
theorem wyler_relative_gap {y : ℝ} (hy : 0 < y) (h : y ^ 4 = wylerK) :
    6.0e-7 < (y - 137.035999084) / y ∧ (y - 137.035999084) / y < 6.2e-7 := by
  obtain ⟨a, b⟩ := wyler_bounds hy h
  constructor
  · rw [lt_div_iff₀ hy]; nlinarith
  · rw [div_lt_iff₀ hy]; nlinarith


/-! ### The ratio is a ratio of Fourier coefficients of the Gaussian (Villain) plaquette weight

Villain plaquette weight on the angle line (unfolded circle): `w_β(x) = exp(−β x²/2)` (retrieved: arXiv:2404.09928).  Its charge-`n` coefficient is
`c_n(β) = ∫ e^{−i n x} w_β(x) dx`.  The Gaussian Fourier transform (Mathlib `fourierIntegral_gaussian`) gives `c_n = √(2π/β) · exp(−n²/(2β))`, hence
`c_n / c_0 = exp(−n²/(2β)) = rc (n²) β`: the heat-kernel ratio of `HeatKernelBridge` is *derived* from the Gaussian weight. -/

/-- charge-`n` Fourier coefficient of the Gaussian plaquette weight. -/
noncomputable def villainCoeff (β : ℝ) (n : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (-(n : ℂ)) * x) * Complex.exp (-((β : ℂ) / 2) * x ^ 2)

theorem villainCoeff_eq {β : ℝ} (hβ : 0 < β) (n : ℝ) :
    villainCoeff β n = ((π / ((β : ℂ) / 2)) ^ (1 / 2 : ℂ)) * Complex.exp (-(n : ℂ) ^ 2 / (4 * ((β : ℂ) / 2))) := by
  unfold villainCoeff
  have hb : 0 < ((β : ℂ) / 2).re := by simp; positivity
  have := fourierIntegral_gaussian hb (-(n : ℂ))
  simpa using this

theorem villainCoeff_zero {β : ℝ} (hβ : 0 < β) :
    villainCoeff β 0 = (π / ((β : ℂ) / 2)) ^ (1 / 2 : ℂ) := by
  rw [villainCoeff_eq hβ]; simp

/-- `c_n / c_0 = exp(−n²/(2β))`. -/
theorem villain_ratio {β : ℝ} (hβ : 0 < β) (n : ℝ) :
    villainCoeff β n / villainCoeff β 0 = Complex.exp (-((n ^ 2 / (2 * β) : ℝ) : ℂ)) := by
  rw [villainCoeff_eq hβ n, villainCoeff_zero hβ]
  have hne : (π / ((β : ℂ) / 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero hπ (div_ne_zero hβc two_ne_zero)
  rw [mul_div_cancel_left₀ _ hne]
  congr 1
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  push_cast
  field_simp
  ring

/-- the charge-1 ratio equals `YMEP.HeatKernel.rc 1 β`. -/
theorem villain_ratio_eq_rc {β : ℝ} (hβ : 0 < β) :
    villainCoeff β 1 / villainCoeff β 0 = ((YMEP.HeatKernel.rc 1 β : ℝ) : ℂ) := by
  rw [villain_ratio hβ 1]
  unfold YMEP.HeatKernel.rc
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- "ratio = α" fixes the variance of the plaquette angle: `σ² = 1/β_α = 2 ln(1/α)`. -/
theorem plaquette_variance {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 / YMEP.HeatKernel.betaAlpha 1 α = 2 * (-Real.log α) := by
  have hl : 0 < -Real.log α := by linarith [Real.log_neg hα0 hα1]
  unfold YMEP.HeatKernel.betaAlpha
  field_simp


/-! `R = |E e^{iθ}| = α`. -/

/-- `4π³ + π² + π` against `1/α`: the gap is `3.0×10⁻⁴`. -/
theorem eddington_gap : 3.0e-4 < 4 * π ^ 3 + π ^ 2 + π - 137.035999084 ∧ 4 * π ^ 3 + π ^ 2 + π - 137.035999084 < 3.1e-4 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  constructor
  · nlinarith [pow_lt_pow_left₀ p1 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0), pow_lt_pow_left₀ p1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)]
  · nlinarith [pow_lt_pow_left₀ p2 (by positivity) (by norm_num : (3 : ℕ) ≠ 0), pow_lt_pow_left₀ p2 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)]

/-- TFPT's stated `α⁻¹ = 137.035994` differs from the input by `5.084×10⁻⁶` (relative `3.7×10⁻⁸`); arithmetic on the cited number. -/
theorem tfpt_stated_gap : (5.0e-6 : ℝ) < 137.035999084 - 137.035994 ∧ (137.035999084 - 137.035994 : ℝ) / 137.035999084 < 3.8e-8 := by
  constructor <;> norm_num

/-- the first circular moment does not determine the distribution: the two-point law on `{±θ₀}` with `cos θ₀ = α` has the same `R = α` as the wrapped normal with
`σ² = 2 ln(1/α)`; so "ratio = α" is one scalar constraint on the plaquette law. -/
theorem two_point_first_moment {α : ℝ} (hα : |α| ≤ 1) :
    (Complex.exp (Complex.I * (Real.arccos α : ℝ)) + Complex.exp (-(Complex.I * (Real.arccos α : ℝ)))) / 2 = (α : ℂ) := by
  have h : Complex.exp (Complex.I * (Real.arccos α : ℝ)) + Complex.exp (-(Complex.I * (Real.arccos α : ℝ))) =
      2 * Complex.cos (Real.arccos α : ℝ) := by
    rw [Complex.cos]; ring_nf
  rw [h, ← Complex.ofReal_cos, Real.cos_arccos (abs_le.mp hα).1 (abs_le.mp hα).2]
  ring

end YMEP.AlphaStructure

