import YMEP.ModelSelection
import YMEP.LeptonClosure
import YMEP.M0FirstPrinciples
import YMEP.ScanCPort

/-!
# YMEP.StatsV2

Statements proved: `log_bf_eq` (`2 ln BF = −ΔBIC`); `ln12_bounds`; `rowA_dAICc`, `rowA_dBIC`, `rowA_bf` (= `bf_v17`);
`rowB_dAIC`, `rowB_dAICc`, `rowB_dBIC`, `rowB_bf`; `n13_dAIC`, `n13_bf`; `interp_decisive_*`.
These are algebraic diagnostics, not a derivation of a Bayesian marginal likelihood.
Historical `dAICc` names subtract the uncorrected saturated penalty and are not ΔAICc.
Parameter sets: Table 5 values correspond to `n = 12`, `k_null = 12`, `χ² = 0.017474`; a historical 13-row example corresponds to
`n = 13`, `k_null = 13`, `χ² = 0.017719`.
-/

namespace YMEP.StatsV2

open Real YMEP.ModelSelection YMEP.Lepton

/-- Kass–Raftery form: `2 ln BF = −ΔBIC`. -/
theorem log_bf_eq (χ2 k kn n : ℝ) : 2 * log (bf χ2 k kn n) = -(bic χ2 k (log n) - kn * log n) := by
  unfold bf
  rw [Real.log_exp]; ring

theorem ln12_bounds : 2.4849066 < log 12 ∧ log 12 < 2.4849067 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h12 : log 12 = 3 * log 2 + log (3 / 2) := by
    have : (12:ℝ) = 2 ^ 3 * (3 / 2) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  obtain ⟨e1, e2⟩ := log_enclosure (x := 3 / 2) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanhTerm] at e1 e2
  norm_num at e1 e2
  constructor <;> linarith

/-! ### Row A: `(n,k,k_null) = (12, 0, 12)`, `χ² = 0.017474` -/

theorem rowA_dAICc : aicc 0.017474 0 12 - 2 * 12 = -23.982526 := by
  unfold aicc; norm_num

theorem rowA_dBIC : -29.8015 < (bic 0.017474 0 (log 12) - 12 * log 12) ∧
    (bic 0.017474 0 (log 12) - 12 * log 12) < -29.8013 := by
  obtain ⟨l1, l2⟩ := ln12_bounds
  unfold bic
  constructor <;> nlinarith

theorem rowA_bf : (2959000 : ℝ) ≤ bf 0.017474 0 12 12 ∧ bf 0.017474 0 12 12 ≤ 2985984 :=
  YMEP.M0.bf_v17

/-! ### Row B: `(12, 1, 12)` -/

theorem rowB_dAIC : (0.017474 : ℚ) + 2 * 1 - 2 * 12 = -21.982526 := by norm_num

theorem rowB_dAICc : aicc 0.017474 1 12 - 2 * 12 = -21.582526 := by
  unfold aicc; norm_num

theorem rowB_dBIC : -27.3166 < (bic 0.017474 1 (log 12) - 12 * log 12) ∧
    (bic 0.017474 1 (log 12) - 12 * log 12) < -27.3164 := by
  obtain ⟨l1, l2⟩ := ln12_bounds
  unfold bic
  constructor <;> nlinarith

theorem rowB_bf : (8.54e5 : ℝ) ≤ bf 0.017474 1 12 12 ∧ bf 0.017474 1 12 12 ≤ 8.62e5 := by
  rw [bf_formula (by norm_num : (0:ℝ) < 12)]
  have h : ((12 : ℝ) - 1) / 2 = (5 : ℕ) + (1 / 2 : ℝ) := by norm_num
  rw [h, Real.rpow_add (by norm_num : (0:ℝ) < 12), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have s1 : (3.4641016 : ℝ) < √12 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have s2 : √12 < (3.4641017 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 := add_one_le_exp (-0.017474 / 2 : ℝ)
  have e2 : exp (-0.017474 / 2 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hp : (0:ℝ) < 12 ^ 5 := by norm_num
  have hq : (0:ℝ) < exp (-0.017474 / 2 : ℝ) := exp_pos _
  constructor <;> nlinarith [mul_pos hp hq]

/-! ### Row C: `(12, 8, 12)` — penalizing all 8 ML-selected integers -/

theorem rowC_dAIC : (0.017474 : ℚ) + 2 * 8 - 2 * 12 = -7.982526 := by norm_num

theorem rowC_dBIC : -9.923 < (bic 0.017474 8 (log 12) - 12 * log 12) ∧
    (bic 0.017474 8 (log 12) - 12 * log 12) < -9.921 := by
  obtain ⟨l1, l2⟩ := ln12_bounds
  unfold bic
  constructor <;> nlinarith

theorem rowC_bf : (142 : ℝ) ≤ bf 0.017474 8 12 12 ∧ bf 0.017474 8 12 12 ≤ 144 := by
  rw [bf_formula (by norm_num : (0:ℝ) < 12)]
  have h : ((12 : ℝ) - 8) / 2 = (2 : ℕ) := by norm_num
  rw [h, Real.rpow_natCast]
  have e1 := add_one_le_exp (-0.017474 / 2 : ℝ)
  have e2 : exp (-0.017474 / 2 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hp : (0:ℝ) < 12 ^ 2 := by norm_num
  have hq : (0:ℝ) < exp (-0.017474 / 2 : ℝ) := exp_pos _
  constructor <;> nlinarith [mul_pos hp hq]

/-! ### `n = 13` -/

theorem n13_dAIC : (0.017719 : ℚ) + 2 * 0 - 2 * 13 = -25.982281 := by norm_num

theorem n13_bf : (1.724e7 : ℝ) ≤ bf 0.017719 0 13 13 ∧ bf 0.017719 0 13 13 ≤ 1.7404e7 :=
  YMEP.ScanC.bf_particles_bounds

/-! ### Scale used by the scripts (`interp`) -/

inductive Interp | decisive | strong | positive | weak | favoursNull
  deriving DecidableEq

open Classical in
/-- `BF > 150` decisive, `> 20` strong, `> 3` positive, `> 1` weak, else favours null. -/
noncomputable def interp (b : ℝ) : Interp :=
  if 150 < b then .decisive else if 20 < b then .strong else if 3 < b then .positive
  else if 1 < b then .weak else .favoursNull

theorem interp_decisive {b : ℝ} (h : 150 < b) : interp b = .decisive := by
  simp [interp, h]

theorem interp_decisive_rowA : interp (bf 0.017474 0 12 12) = .decisive :=
  interp_decisive (by linarith [rowA_bf.1])

theorem interp_decisive_rowB : interp (bf 0.017474 1 12 12) = .decisive :=
  interp_decisive (by linarith [rowB_bf.1])

theorem interp_decisive_n13 : interp (bf 0.017719 0 13 13) = .decisive :=
  interp_decisive (by linarith [n13_bf.1])

theorem interp_strong_rowC : interp (bf 0.017474 8 12 12) = .strong := by
  have hb := rowC_bf
  unfold interp
  have h1 : ¬ (150 < bf 0.017474 8 12 12) := by linarith [hb.2]
  have h2 : 20 < bf 0.017474 8 12 12 := by linarith [hb.1]
  simp [h1, h2]

end YMEP.StatsV2
