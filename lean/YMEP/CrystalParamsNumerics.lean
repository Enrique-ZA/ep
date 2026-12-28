import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import YMEP.LeptonClosure
import YMEP.PhaseSlip

/-!
# YMEP.CrystalParamsNumerics

Statements proved: `xi_val`; `sqrtAlpha_bounds`; `phiZak_val` (`φ_Zak ∈ (0.89073219, 0.89073220)`); `phiZak_not_quantized`
(`φ_Zak ∉ {0, π}`); `parity_phase_pm_one` (`P_{π/a}P₀ = ±1`); `Cv_val`; `nu_val`; `KF_val`; `AF_val`; `AF_eq_PhaseSlip`.
-/

namespace YMEP.Crystal

open Real YMEP.Lepton

theorem xi_val : 0.00714603364 < xiB ∧ xiB < 0.00714603371 := by
  obtain ⟨x1, x2⟩ := xiB_bounds
  constructor
  · exact lt_of_le_of_lt (by norm_num) x1
  · exact lt_of_lt_of_le x2 (by norm_num)

theorem sqrtAlpha_bounds : 0.0854245431 < √(YMEP.AlphaParams.alpha) ∧ √(YMEP.AlphaParams.alpha) < 0.0854245432 := by
  unfold YMEP.AlphaParams.alpha
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `φ_Zak = √α N_c (1 + √α/2)` with `N_c = 10`. -/
noncomputable def phiZak : ℝ := √(YMEP.AlphaParams.alpha) * 10 * (1 + √(YMEP.AlphaParams.alpha) / 2)

theorem phiZak_val : 0.89073219 < phiZak ∧ phiZak < 0.89073220 := by
  obtain ⟨s1, s2⟩ := sqrtAlpha_bounds
  unfold phiZak
  constructor
  · have h1 : (0.89073219 : ℝ) < 0.0854245431 * 10 * (1 + 0.0854245431 / 2) := by norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : (0.0854245432 : ℝ) * 10 * (1 + 0.0854245432 / 2) < 0.89073220 := by norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

/-- the internal Zak phase of the draft is not a quantized value. -/
theorem phiZak_not_quantized : phiZak ≠ 0 ∧ phiZak ≠ π := by
  obtain ⟨z1, z2⟩ := phiZak_val
  have p := pi_gt_three
  constructor <;> intro h <;> linarith

/-- retrieved Eq. (23): the parity product of two signs is a sign, so `e^{iφ₀} = ±1`. -/
theorem parity_phase_pm_one {P Q : ℤ} (hP : P = 1 ∨ P = -1) (hQ : Q = 1 ∨ Q = -1) :
    P * Q = 1 ∨ P * Q = -1 := by
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;> simp

theorem Cv_val : 21.98137 < π / (2 * 10 * xiB) ∧ π / (2 * 10 * xiB) < 21.98138 := by
  obtain ⟨x1, x2⟩ := xi_val
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem nu_val : 0.0714603364 < 10 * xiB ∧ 10 * xiB < 0.0714603371 := by
  obtain ⟨x1, x2⟩ := xi_val
  constructor <;> linarith

theorem KF_val : 0.010719050 < 1.5 * xiB ∧ 1.5 * xiB < 0.010719051 := by
  obtain ⟨x1, x2⟩ := xi_val
  constructor <;> linarith

/-- `A_F = (1/ξ)(1/R*)√(3/4)`, `R*` the lepton closure (`particles.c`). -/
noncomputable def AF : ℝ := (1 / xiB) * (1 / Rstar) * √(3 / 4)

theorem sqrt34_bounds : 0.866025403 < √(3 / 4 : ℝ) ∧ √(3 / 4 : ℝ) < 0.866025404 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem AF_val : 0.586113 < AF ∧ AF < 0.586114 := by
  obtain ⟨x1, x2⟩ := xi_val
  obtain ⟨r1, r2⟩ := Rstar_bounds
  obtain ⟨s1, s2⟩ := sqrt34_bounds
  have hx : 0 < xiB := lt_trans (by norm_num) x1
  have hr : 0 < Rstar := lt_trans (by norm_num) r1
  unfold AF
  constructor
  · have h1 : (0.586113 : ℝ) < (1 / 0.00714603371) * (1 / 206.76839) * 0.866025403 := by norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : (1 / 0.00714603364 : ℝ) * (1 / 206.76838) * 0.866025404 < 0.586114 := by norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

/-- `AF` equals `PhaseSlip.AFriedel ξ r` with `r = 1/R*`. -/
theorem AF_eq_PhaseSlip : AF = YMEP.PhaseSlip.AFriedel xiB (1 / Rstar) := by
  unfold AF YMEP.PhaseSlip.AFriedel; rfl

end YMEP.Crystal
