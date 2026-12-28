import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# YMEP.ModelSelection — AICc / BIC / Bayes factor / bootstrap of `particle_phys10`, `particle_phys11`

`AICc = χ² + 2k + 2k(k+1)/(n−k−1)`, `BIC = χ² + k ln n`; null: `AICc = 2k_null`, `BIC = k_null ln n`;
`BF₁₀ = exp(−ΔBIC/2)`; bootstrap `m_synth = m_pred + N(0,σ)`.

Statements proved: `bf_formula` (`BF = n^{(k_null−k)/2} e^{−χ²/2}`); `exp_neg_half_bounds`;
`bf_bounds_chi2_le_one` (`½ n^{Δk/2} ≤ BF ≤ n^{Δk/2}` for `χ² ∈ [0,1]`); `bf_A_phys11`
(`14398 ≤ BF ≤ 14641` for `n=11, k=3, k_null=11, χ²=0.033031`); `aicc_A` (`= χ² − 88/7`);
`aicc_B` (`= χ² + 11`); `aicc_B_gt_null`; `bootstrap_stat_eq_draw`
(`((m+σε)−m)/σ = ε`); `bootstrap_inside_iff` (`|σε| ≤ σ ↔ |ε| ≤ 1`).
-/

namespace YMEP.ModelSelection

open Real

/-- phys11 `aicc` (denominator `n − k − 1 > 0`). -/
def aicc (χ2 k n : ℚ) : ℚ := χ2 + 2 * k + 2 * k * (k + 1) / (n - k - 1)

/-- phys11 `bic` (the `ln n` factor kept symbolic as `L`). -/
def bic (χ2 k L : ℝ) : ℝ := χ2 + k * L

/-- Bayes factor from BIC against the null `χ²_null = 0` with `k_null` parameters. -/
noncomputable def bf (χ2 k kn n : ℝ) : ℝ := exp (-((bic χ2 k (log n)) - kn * log n) / 2)

theorem bf_formula {n : ℝ} (hn : 0 < n) (χ2 k kn : ℝ) :
    bf χ2 k kn n = n ^ ((kn - k) / 2) * exp (-χ2 / 2) := by
  unfold bf bic
  rw [Real.rpow_def_of_pos hn, ← Real.exp_add]
  congr 1
  ring

theorem exp_neg_half_bounds {χ2 : ℝ} (h0 : 0 ≤ χ2) (h1 : χ2 ≤ 1) :
    1 / 2 ≤ exp (-χ2 / 2) ∧ exp (-χ2 / 2) ≤ 1 := by
  constructor
  · have := add_one_le_exp (-χ2 / 2)
    linarith
  · exact exp_le_one_iff.mpr (by linarith)

/-- For `χ² ∈ [0,1]`: `½ n^{(k_null−k)/2} ≤ BF ≤ n^{(k_null−k)/2}`. -/
theorem bf_bounds_chi2_le_one {n : ℝ} (hn : 0 < n) {χ2 : ℝ} (h0 : 0 ≤ χ2) (h1 : χ2 ≤ 1)
    (k kn : ℝ) :
    (1 / 2) * n ^ ((kn - k) / 2) ≤ bf χ2 k kn n ∧ bf χ2 k kn n ≤ n ^ ((kn - k) / 2) := by
  rw [bf_formula hn]
  have hp : 0 < n ^ ((kn - k) / 2) := Real.rpow_pos_of_pos hn _
  obtain ⟨a, b⟩ := exp_neg_half_bounds h0 h1
  constructor <;> nlinarith

/-- phys11 version A (`n = 11`, `k = 3`, `k_null = 11`, `χ² = 0.033031`): `BF ∈ [14398, 14641]`. -/
theorem bf_A_phys11 : (14398 : ℝ) ≤ bf 0.033031 3 11 11 ∧ bf 0.033031 3 11 11 ≤ 14641 := by
  rw [bf_formula (by norm_num : (0:ℝ) < 11)]
  have h8 : ((11 : ℝ) - 3) / 2 = (4 : ℕ) := by norm_num
  rw [h8, Real.rpow_natCast]
  have e1 := add_one_le_exp (-0.033031 / 2 : ℝ)
  have e2 : exp (-0.033031 / 2 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  constructor <;> nlinarith

/-- phys11 AICc (version A, `k = 3`): `AICc_A − 2·k_null = χ² − 88/7`. -/
theorem aicc_A (χ2 : ℚ) : aicc χ2 3 11 - 2 * 11 = χ2 - 88 / 7 := by
  unfold aicc; norm_num; ring

/-- phys11 AICc (version B, `k = 6`): `AICc_B − 2·k_null = χ² + 11`. -/
theorem aicc_B (χ2 : ℚ) : aicc χ2 6 11 - 2 * 11 = χ2 + 11 := by
  unfold aicc; norm_num; ring

theorem aicc_B_gt_null {χ2 : ℚ} (h : 0 ≤ χ2) : 0 < aicc χ2 6 11 - 2 * 11 := by
  rw [aicc_B]; linarith

/-- The phys11 bootstrap statistic `(m_synth − m_pred)/σ` equals the draw `ε`. -/
theorem bootstrap_stat_eq_draw {m σ ε : ℝ} (hσ : σ ≠ 0) : ((m + σ * ε) - m) / σ = ε := by
  field_simp; ring

/-- phys10 "inside 1σ" bootstrap: `|σ ε| ≤ σ ↔ |ε| ≤ 1`. -/
theorem bootstrap_inside_iff {σ ε : ℝ} (hσ : 0 < σ) : |σ * ε| ≤ σ ↔ |ε| ≤ 1 := by
  rw [abs_mul, abs_of_pos hσ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end YMEP.ModelSelection
