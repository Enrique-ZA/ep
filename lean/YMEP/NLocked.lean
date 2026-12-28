import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import YMEP.OddSpectrum

/-!
# YMEP.NLocked — `assign_N_locked` (`particle_phys2 … 11`)

`assign_N_locked` collects odd integers `N` with `|N_eff − N| < 1`, then selects by representation sign.

Statements proved: `odd_unique`, `candidates_subsingleton` (at most one odd integer within `<1` of a
real `x`); `z_lt_one_of_sigmaN_ge_three` (if `3 m₀ ≤ σ`, `|N_eff − N| < 1`, `|δ| ≤ 2`, then
`|(N+δ)m₀ − N_eff m₀|/σ < 1`); `sigmaN_heavy` (`σ/m₀ ≥ 3` for charm, bottom, top, W, Z, H with
`particle_phys.py` uncertainties); `sigmaN_testable` (`σ/m₀ < 2` for τ, u/d, s).
-/

namespace YMEP.NLocked

open YMEP.PDG YMEP.OddSpectrum

/-- At most one odd integer lies strictly within 1 of `x`. -/
theorem odd_unique {x : ℝ} {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hxa : |x - a| < 1) (hxb : |x - b| < 1) : a = b := by
  rw [abs_lt] at hxa hxb
  have h1 : (a : ℝ) - b < 2 := by linarith [hxa.1, hxa.2, hxb.1, hxb.2]
  have h2 : (-2 : ℝ) < (a : ℝ) - b := by linarith [hxa.1, hxa.2, hxb.1, hxb.2]
  have h1' : a - b < 2 := by exact_mod_cast h1
  have h2' : -2 < a - b := by exact_mod_cast h2
  omega

/-- The candidate set of `assign_N_locked` is a subsingleton. -/
theorem candidates_subsingleton (x : ℝ) :
    {N : ℤ | N % 2 = 1 ∧ |x - N| < 1}.Subsingleton := by
  intro a ha b hb
  exact odd_unique ha.1 hb.1 ha.2 hb.2

/-- If the experimental width in units of `m₀` is `≥ 3`, then `|z| < 1`. -/
theorem z_lt_one_of_sigmaN_ge_three {m0 σ Neff N δ : ℝ} (hm0 : 0 < m0) (hσ : 3 * m0 ≤ σ)
    (hN : |Neff - N| < 1) (hδ : |δ| ≤ 2) :
    |(N + δ) * m0 - Neff * m0| / σ < 1 := by
  have hσ0 : 0 < σ := by linarith
  rw [div_lt_one hσ0]
  have h : |(N + δ) * m0 - Neff * m0| = |δ - (Neff - N)| * m0 := by
    rw [← abs_of_pos hm0, ← abs_mul, abs_of_pos hm0]; congr 1; ring
  rw [h]
  have h1 : |δ - (Neff - N)| ≤ |δ| + |Neff - N| := abs_sub _ _
  have h2 : |δ - (Neff - N)| < 3 := by linarith
  nlinarith

/-- Experimental width in units of `m₀ = m_μ/207` (`particle_phys.py` uncertainties). -/
def sigmaN (σ : ℚ) : ℚ := σ / m0

theorem sigmaN_heavy :
    3 ≤ sigmaN (46/10) ∧ 3 ≤ sigmaN 7 ∧ 3 ≤ sigmaN 290 ∧
    3 ≤ sigmaN (133/10) ∧ 3 ≤ sigmaN 2 ∧ 3 ≤ sigmaN 110 := by
  simp only [sigmaN, m0, pp_mu]; norm_num

theorem sigmaN_testable :
    sigmaN (12/100) < 2 ∧ sigmaN (7/100) < 2 ∧ sigmaN (8/10) < 2 := by
  simp only [sigmaN, m0, pp_mu]; norm_num

end YMEP.NLocked
