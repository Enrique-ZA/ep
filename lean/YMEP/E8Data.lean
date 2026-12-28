import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import YMEP.TFPTClosure

/-!
# YMEP.E8Data — arithmetic of the specified E8 exponent data at Coxeter number 30

Statements proved:
* `exponents_eq`, `rank_eq_totient`, `sum_exponents`, `roots_eq`, `dim_eq`: the specified coprime exponent list gives `rank = 8`, `|Φ| = 240`, `dim = 248`;
* `c3_eq`, `phiBase_eq`, `dtop_eq`: `c₃ = 1/(rank·π)`, `φ_base = (4/3) c₃`, `δ_top = 48 c₃⁴`;
* `b1_eq`, `M_eq`: `b₁ = (4/3)·3 + (1/10)·1 = 41/10` and `M = 10 b₁ = 41`.
Not derived here: that TFPT's seam constant is `1/(rank·π)`, and the factors `4/3`, `48`.
The root-system identification is specified. A Coxeter number alone does not
determine a root system or its exponents.
-/

namespace YMEP.E8

/-- the Coxeter number of `E₈` (YM Lean: `SimpleType.hvee .E8 = 30`; the Coxeter and dual Coxeter numbers coincide for simply-laced types). -/
def coxeter : ℕ := 30

/-- the exponents of `E₈`: integers in `[1, 30)` coprime to `30`. -/
def exponents : Finset ℕ := (Finset.range coxeter).filter (fun m => 1 ≤ m ∧ Nat.Coprime m coxeter)

theorem exponents_eq : exponents = {1, 7, 11, 13, 17, 19, 23, 29} := by decide

theorem rank_eq_totient : exponents.card = Nat.totient coxeter ∧ Nat.totient coxeter = 8 := by
  constructor
  · rw [Nat.totient_eq_card_coprime]
    decide
  · decide

theorem sum_exponents : ∑ m ∈ exponents, m = 120 := by decide

/-- `|Φ| = 2 Σ m_i = rank · h = 240`. -/
theorem roots_eq : 2 * ∑ m ∈ exponents, m = 240 ∧ 240 = 8 * coxeter := by
  constructor
  · rw [sum_exponents]
  · decide

/-- `dim g = Σ (2 m_i + 1) = rank + |Φ| = 248` (agrees with `YMLean.Closure.SimpleType.dim .E8 = 248`). -/
theorem dim_eq : ∑ m ∈ exponents, (2 * m + 1) = 248 ∧ 8 + 240 = 248 := by
  constructor
  · decide
  · norm_num

/-! ### The TFPT constants as `c₃` times integers -/

open Real YMEP.TFPT

theorem c3_eq : c3 = 1 / (((Nat.totient coxeter : ℕ) : ℝ) * π) := by
  have h : Nat.totient coxeter = 8 := rank_eq_totient.2
  rw [h]
  unfold YMEP.TFPT.c3
  push_cast
  ring

theorem phiBase_eq : phiBase = 4 / 3 * c3 := by
  unfold YMEP.TFPT.phiBase YMEP.TFPT.c3
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem dtop_eq : dtop = 48 * c3 ^ 4 := by
  unfold YMEP.TFPT.dtop YMEP.TFPT.c3
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- one-loop `U(1)_Y` coefficient of the Standard Model in GUT normalisation: `(4/3) n_g + (1/10) n_H`. -/
def b1Formula (ng nH : ℚ) : ℚ := 4 / 3 * ng + 1 / 10 * nH

theorem b1_eq : b1Formula 3 1 = 41 / 10 := by norm_num [b1Formula]

/-- the transport budget `M = 10 b₁ = 41`. -/
theorem M_eq : 10 * b1Formula 3 1 = 41 := by norm_num [b1Formula]

theorem b1_real : YMEP.TFPT.b1 = ((b1Formula 3 1 : ℚ) : ℝ) := by
  rw [b1_eq]; unfold YMEP.TFPT.b1; norm_num

end YMEP.E8
