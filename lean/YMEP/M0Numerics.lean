import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import YMEP.V2Constants
import YMEP.AlphaParams
import YMEP.M0FirstPrinciples

/-!
# YMEP.M0Numerics — certified values of §3.3–§3.8 of `pre-draft v2`

Statements proved: `alpha11_bounds` (`α^11 ∈ (3.12477, 3.12478)·10⁻²⁴`); `cos2_bounds`; `beta2loop_bounds`
(`1+α(1−D) ∈ (0.92702, 0.92703)`); `frad_bounds` (`∈ (1.006118, 1.006120)`); `m0bare_bounds` (`∈ (0.50731, 0.50733)`);
`m0_bounds_constants` (`0.510425 < m₀ < 0.510429`, no hypothesis on `M*`); `muon_ratio_bounds`
(`206.99 < m_μ/m₀ < 207.01`, `m_μ = 105.6583745`); `muon_round` (`round(m_μ/m₀) = 207`).
-/

namespace YMEP.M0Num

open Real YMEP.AlphaParams YMEP.V2Constants

theorem alpha11_bounds : 3.12477e-24 < alpha ^ 11 ∧ alpha ^ 11 < 3.12478e-24 := by
  unfold alpha; constructor <;> norm_num

theorem sqrt5_tight : 2.236067977 < √5 ∧ √5 < 2.236067978 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cos2_bounds : 0.904508497 < cos (π / 10) ^ 2 ∧ cos (π / 10) ^ 2 < 0.904508498 := by
  rw [YMEP.M0.cos_sq_pi_div_ten]
  obtain ⟨a, b⟩ := sqrt5_tight
  constructor <;> linarith

theorem beta2loop_bounds : 0.92702 < 1 + alpha * (1 - 11) ∧ 1 + alpha * (1 - 11) < 0.92703 := by
  unfold alpha; constructor <;> norm_num

theorem frad_bounds :
    1.006118 < 1 + alpha * cos (π / 10) ^ 2 * (1 + alpha * (1 - 11)) ∧
    1 + alpha * cos (π / 10) ^ 2 * (1 + alpha * (1 - 11)) < 1.006120 := by
  obtain ⟨c1, c2⟩ := cos2_bounds
  have ha : (0:ℝ) < alpha := by unfold alpha; norm_num
  have hb : (0:ℝ) < 1 + alpha * (1 - 11) := by unfold alpha; norm_num
  unfold alpha at *
  constructor
  · have h1 : (1.006118 : ℝ) < 1 + (1 / 137.035999084) * 0.904508497 * (1 + (1 / 137.035999084) * (1 - 11)) := by
      norm_num
    exact h1.trans_le (by gcongr)
  · have h2 : 1 + (1 / 137.035999084) * 0.904508498 * (1 + (1 / 137.035999084) * (1 - 11)) < (1.006120 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt (by gcongr) h2

theorem m0bare_bounds : 0.50731 < (1000 / 15 : ℝ) * mPlStarMeV * alpha ^ 11 ∧
    (1000 / 15 : ℝ) * mPlStarMeV * alpha ^ 11 < 0.50733 := by
  obtain ⟨m1, m2⟩ := mPlStar_bounds
  obtain ⟨a1, a2⟩ := alpha11_bounds
  have ha : (0:ℝ) < alpha ^ 11 := by unfold alpha; positivity
  constructor
  · have h1 : (0.50731 : ℝ) < (1000 / 15 : ℝ) * 2.43532e21 * 3.12477e-24 := by norm_num
    exact h1.trans_le (by gcongr)
  · have h2 : (1000 / 15 : ℝ) * 2.43533e21 * 3.12478e-24 < 0.50733 := by norm_num
    exact lt_of_le_of_lt (by gcongr) h2

theorem m0_bounds_constants :
    0.510425 < YMEP.M0.m0Formula 1 1000 15 mPlStarMeV alpha 11 (cos (π / 10) ^ 2) ∧
    YMEP.M0.m0Formula 1 1000 15 mPlStarMeV alpha 11 (cos (π / 10) ^ 2) < 0.510429 := by
  obtain ⟨m1, m2⟩ := mPlStar_bounds
  obtain ⟨c1, c2⟩ := cos2_bounds
  unfold YMEP.M0.m0Formula alpha
  have hb : (0:ℝ) ≤ 1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)) := by norm_num
  have hM : (0:ℝ) < mPlStarMeV := by linarith
  constructor
  · have h1 : (0.510425 : ℝ) < ((1:ℝ) * 1000 / 15) * 2.43532e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.904508497 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) := by
      norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : ((1:ℝ) * 1000 / 15) * 2.43533e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.904508498 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) < 0.510429 := by
      norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

/-- `m_μ = 105.6583745` MeV (PDG 2024 value used in the scripts). -/
def mMu : ℝ := 105.6583745

theorem muon_ratio_bounds :
    206.99 < mMu / YMEP.M0.m0Formula 1 1000 15 mPlStarMeV alpha 11 (cos (π / 10) ^ 2) ∧
    mMu / YMEP.M0.m0Formula 1 1000 15 mPlStarMeV alpha 11 (cos (π / 10) ^ 2) < 207.01 := by
  obtain ⟨m1, m2⟩ := m0_bounds_constants
  unfold mMu
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem muon_round :
    round (mMu / YMEP.M0.m0Formula 1 1000 15 mPlStarMeV alpha 11 (cos (π / 10) ^ 2)) = 207 := by
  obtain ⟨r1, r2⟩ := muon_ratio_bounds
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

end YMEP.M0Num
