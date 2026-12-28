import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import YMEP.CrystalParamsNumerics
import YMEP.PNBridge

/-!
# YMEP.HandTypedAudit
-/

namespace YMEP.Audit

open Real

/-- Casimir `j(j+1)` of spin `j`. -/
def casimir (j : ℚ) : ℚ := j * (j + 1)

theorem casimir_half : casimir (1 / 2) = 3 / 4 := by unfold casimir; norm_num

theorem sqrt_casimir_half : √((casimir (1 / 2) : ℚ) : ℝ) = √3 / 2 := by
  have h : ((casimir (1 / 2) : ℚ) : ℝ) = 3 / 4 := by rw [casimir_half]; norm_num
  rw [h]
  rw [show (3 / 4 : ℝ) = (√3 / 2) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- `A_F`'s `√(3/4)` is the spin-1/2 magnitude `√(s(s+1))`. -/
theorem AF_spin_magnitude :
    YMEP.Crystal.AF = (1 / YMEP.Lepton.xiB) * (1 / YMEP.Lepton.Rstar) * √((casimir (1 / 2) : ℚ) : ℝ) := by
  have h : ((casimir (1 / 2) : ℚ) : ℝ) = 3 / 4 := by rw [casimir_half]; norm_num
  rw [h]; rfl

/-- `−(n−1)/(n+2) = −3/4` iff `n = 10` (for `n ≠ −2`). -/
theorem phiBoson_eq_neg_casimir_iff (n : ℝ) (hn : n + 2 ≠ 0) :
    -(n - 1) / (n + 2) = -((casimir (1 / 2) : ℚ) : ℝ) ↔ n = 10 := by
  have h : ((casimir (1 / 2) : ℚ) : ℝ) = 3 / 4 := by rw [casimir_half]; norm_num
  rw [h, div_eq_iff hn]
  constructor <;> intro e <;> linarith

/-- `D = 11` has several expressions (so it is not singled out). -/
theorem D_candidates : (11 : ℕ) = 3 + 1 + 7 ∧ (11 : ℕ) = 10 + 1 ∧ (11 : ℕ) = 15 - 4 := by
  decide

/-- a numerological expression for `207`. -/
theorem numerology_207 : (207 : ℕ) = 15 * 15 - (3 + 15) := by decide

/-- Friedel-sum-rule degeneracy for spin `s`: `2s+1 = 2` at `s = 1/2`, the same `2` that multiplies `arctan` in `δ_PN = −(2/π) arctan(N_c/N)·…`
(retrieved: spin-degenerate impurity `n_d = (2/π) δ(0)`, Friedel sum rule). A third source of the factor `2`, next to `m = 2` crossings per unit linking. -/
theorem friedel_degeneracy_half : (2 * (1 / 2 : ℚ) + 1) = 2 := by norm_num

/-- the three independent readings of the prefactor `2/π`: `m = 2` crossings/unit linking (`PNBridge`), spin-½ degeneracy, and the symmetric-channel
phase `2 arctan` of a δ-vertex (Kottos–Smilansky); they agree numerically. -/
theorem prefactor_two_readings : (2 : ℚ) = 2 * (1 / 2) + 1 ∧ (2 : ℚ) = 1 + 1 := by norm_num

end YMEP.Audit
