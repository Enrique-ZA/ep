import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# YMEP.Yukawa — the Fritzsch mass matrix and `m = y v / √2` (generator2/3/4)

`fritzsch_mass_matrix(m₁,m₂,m₃) = [[0,C,0],[C,0,B],[0,B,A]]` with `A = m₃`, `B = √(m₂m₃)`, `C = √(m₁m₂)`.

Statements proved: `det_fritzsch`, `det_fritzschMass` (`det = −m₁m₂m₃`); `trace_fritzsch` (`= A`);
`zero_entries` (entries (1,1), (2,2), (1,3) vanish); `diagonal_entry_nonzero` (entry (3,3) is `m₃`);
`no_exact_eigenvalues` (for `0 < m₁ < m₂ < m₃`, no signs `s_i` give `Σ s_i m_i = m₃`);
`yukawa_roundtrip` (`(√2 m/v)·v/√2 = m`).
-/

namespace YMEP.Yukawa

open Matrix

/-- Fritzsch texture matrix with general entries `A B C`. -/
def fritzsch (A B C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, C, 0; C, 0, B; 0, B, A]

/-- The script's choice `A = m₃, B = √(m₂m₃), C = √(m₁m₂)`. -/
noncomputable def fritzschMass (m₁ m₂ m₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fritzsch m₃ (Real.sqrt (m₂ * m₃)) (Real.sqrt (m₁ * m₂))

theorem det_fritzsch (A B C : ℝ) : (fritzsch A B C).det = -(C ^ 2 * A) := by
  rw [Matrix.det_fin_three]
  simp only [fritzsch, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  ring

theorem det_fritzschMass {m₁ m₂ m₃ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    (fritzschMass m₁ m₂ m₃).det = -(m₁ * m₂ * m₃) := by
  unfold fritzschMass
  rw [det_fritzsch, Real.sq_sqrt (mul_nonneg h₁ h₂)]

theorem trace_fritzsch (A B C : ℝ) : (fritzsch A B C).trace = A := by
  simp [fritzsch, Matrix.trace, Fin.sum_univ_three]

/-- Entries (1,1), (2,2) and (1,3) vanish. -/
theorem zero_entries (m₁ m₂ m₃ : ℝ) :
    fritzschMass m₁ m₂ m₃ 0 0 = 0 ∧ fritzschMass m₁ m₂ m₃ 1 1 = 0 ∧
    fritzschMass m₁ m₂ m₃ 0 2 = 0 := by
  simp [fritzschMass, fritzsch]

/-- The (3,3) entry is `m₃`. -/
theorem diagonal_entry_nonzero {m₁ m₂ m₃ : ℝ} (h : m₃ ≠ 0) :
    fritzschMass m₁ m₂ m₃ 2 2 ≠ 0 := by
  simpa [fritzschMass, fritzsch] using h

/-- No assignment of signs to `m₁ m₂ m₃` has trace `m₃` unless `m₁ = m₂`. -/
theorem no_exact_eigenvalues {m₁ m₂ m₃ : ℝ} (h₁ : 0 < m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (s₁ s₂ s₃ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hs₃ : s₃ = 1 ∨ s₃ = -1) :
    s₁ * m₁ + s₂ * m₂ + s₃ * m₃ ≠ m₃ := by
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
    intro h <;> linarith

/-- Yukawa round trip, exact for `v ≠ 0`. -/
theorem yukawa_roundtrip (m v : ℝ) (hv : v ≠ 0) :
    (Real.sqrt 2 * m / v) * v / Real.sqrt 2 = m := by
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

end YMEP.Yukawa
