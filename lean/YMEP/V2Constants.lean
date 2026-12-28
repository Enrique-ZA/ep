import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# YMEP.V2Constants — physical inputs and the Planck-mass chain with certified bounds

Statements proved: `mPlStar_sq`; `mPlStar_bounds` (`2.43532×10²¹ < M*_Pl < 2.43533×10²¹` MeV, exact constants);
`mPlStarScript_bounds` (same interval with the scripts' rounded `ħ` and `eV→kg`); `sigmaM0_rel_value`
(`1.1237×10⁻⁵ < ½ G_unc/G < 1.1238×10⁻⁵`).
-/

namespace YMEP.V2Constants

open Real

/-- SI exact: Planck constant (J·s). -/
def hPlanck : ℝ := 6.62607015e-34
/-- SI exact: speed of light (m/s). -/
def cLight : ℝ := 299792458
/-- SI exact: elementary charge (C), so `1 eV = e` joule. -/
def eCharge : ℝ := 1.602176634e-19
/-- CODATA 2018: Newtonian constant (m³ kg⁻¹ s⁻²). -/
def Gnewton : ℝ := 6.67430e-11
/-- CODATA 2018 standard uncertainty of `G`. -/
def Gunc : ℝ := 0.00015e-11

/-- `ħ = h/(2π)`. -/
noncomputable def hbar : ℝ := hPlanck / (2 * π)
/-- `1 eV/c²` in kg. -/
noncomputable def eVkg : ℝ := eCharge / cLight ^ 2

/-- scripts' rounded values. -/
def hbarScript : ℝ := 1.054571817e-34
def eVkgScript : ℝ := 1.78266192e-36

/-- `M_Pl = √(ħc/G)` in kg, converted to MeV, divided by `√(8π)`. -/
noncomputable def mPlStarWith (hb ev : ℝ) : ℝ :=
  sqrt (hb * cLight / Gnewton) / (ev * 1e6) / sqrt (8 * π)

noncomputable def mPlStarMeV : ℝ := mPlStarWith hbar eVkg
noncomputable def mPlStarScriptMeV : ℝ := mPlStarWith hbarScript eVkgScript

theorem mPlStarWith_sq {hb ev : ℝ} (hhb : 0 < hb) (_hev : 0 < ev) :
    mPlStarWith hb ev ^ 2 = hb * cLight / Gnewton / (ev * 1e6) ^ 2 / (8 * π) := by
  unfold mPlStarWith
  have h1 : 0 ≤ hb * cLight / Gnewton := by unfold cLight Gnewton; positivity
  rw [div_pow, div_pow, sq_sqrt h1, sq_sqrt (by positivity)]

theorem mPlStar_sq :
    mPlStarMeV ^ 2 = hPlanck * cLight ^ 5 / (16 * π ^ 2 * Gnewton * eCharge ^ 2 * 1e12) := by
  unfold mPlStarMeV hbar eVkg
  have hh : 0 < hbar := by unfold hbar hPlanck; positivity
  have he : 0 < eVkg := by unfold eVkg eCharge cLight; positivity
  have := mPlStarWith_sq hh he
  unfold hbar eVkg at this
  rw [this]
  have hc : cLight ≠ 0 := by unfold cLight; norm_num
  have hG : Gnewton ≠ 0 := by unfold Gnewton; norm_num
  have he' : eCharge ≠ 0 := by unfold eCharge; norm_num
  field_simp
  ring

/-- helper: `a < S` from `a² < S²`. -/
theorem lt_of_sq_lt' {a S : ℝ} (ha : 0 ≤ a) (hS : 0 ≤ S) (h : a ^ 2 < S ^ 2) : a < S := by
  by_contra hc
  have hc' := not_lt.mp hc
  nlinarith

theorem lt_of_sq_lt'' {a S : ℝ} (ha : 0 ≤ a) (hS : 0 ≤ S) (h : S ^ 2 < a ^ 2) : S < a := by
  by_contra hc
  have hc' := not_lt.mp hc
  nlinarith

theorem mPlStar_nonneg : 0 ≤ mPlStarMeV := by
  unfold mPlStarMeV mPlStarWith hbar eVkg hPlanck cLight eCharge
  positivity

theorem mPlStar_bounds : 2.43532e21 < mPlStarMeV ∧ mPlStarMeV < 2.43533e21 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hS := mPlStar_nonneg
  have hsq := mPlStar_sq
  have hp : (0:ℝ) < π := pi_pos
  constructor
  · apply lt_of_sq_lt' (by norm_num) hS
    rw [hsq, lt_div_iff₀ (by unfold Gnewton eCharge; positivity)]
    unfold hPlanck cLight Gnewton eCharge
    nlinarith [mul_pos hp hp, sq_nonneg (π - 3.141593)]
  · apply lt_of_sq_lt'' (by norm_num) hS
    rw [hsq, div_lt_iff₀ (by unfold Gnewton eCharge; positivity)]
    unfold hPlanck cLight Gnewton eCharge
    nlinarith [mul_pos hp hp, sq_nonneg (π - 3.141592)]

theorem mPlStarScript_bounds : 2.43532e21 < mPlStarScriptMeV ∧ mPlStarScriptMeV < 2.43533e21 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hp : (0:ℝ) < π := pi_pos
  have hh : 0 < hbarScript := by unfold hbarScript; norm_num
  have he : 0 < eVkgScript := by unfold eVkgScript; norm_num
  have key : mPlStarScriptMeV ^ 2 =
      1.054571817e-34 * 299792458 / 6.67430e-11 / (1.78266192e-36 * 1e6) ^ 2 / (8 * π) := by
    unfold mPlStarScriptMeV
    rw [mPlStarWith_sq hh he]
    rfl
  have hS : 0 ≤ mPlStarScriptMeV := by
    unfold mPlStarScriptMeV mPlStarWith hbarScript eVkgScript cLight Gnewton; positivity
  constructor
  · apply lt_of_sq_lt' (by norm_num) hS
    rw [key, lt_div_iff₀ (by positivity)]
    nlinarith [p2]
  · apply lt_of_sq_lt'' (by norm_num) hS
    rw [key, div_lt_iff₀ (by positivity)]
    nlinarith [p1]

theorem sigmaM0_rel_value :
    (1.1237e-5 : ℝ) < (0.5 : ℝ) * Gunc / Gnewton ∧ (0.5 : ℝ) * Gunc / Gnewton < (1.1238e-5 : ℝ) := by
  unfold Gunc Gnewton
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end YMEP.V2Constants
