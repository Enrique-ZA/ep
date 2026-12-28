import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import YMEP.PDGInputs

/-!
# YMEP.OddSpectrum — `particle_phys.py` (odd-integer mass quantum)

`m₀ = m_μ/207`; `N = nearest_odd(m/m₀)`; `m_pred = N m₀`.

Statements proved: `nearestOdd_odd`; `abs_nearestOdd_sub_le` (`|nearestOdd x − x| ≤ 1`);
`rel_err_le` (relative error `≤ 1/x`); `rel_err_le_of_ge_2000` (`≤ 1/2000` for `x ≥ 2000`);
`m0_value`; `heavy_Ncalc_ge_2000` (`m/m₀ ≥ 2000` for charm, bottom, top, W, Z, H with the script's
inputs); `charm_rel_err_le`; `tau_N` (`= 3481`); `charm_N` (`= 2493`).
-/

namespace YMEP.OddSpectrum

open YMEP.PDG

/-- `nearest_odd` of the script. -/
def nearestOdd (x : ℚ) : ℤ :=
  if round x % 2 = 0 then (if x > (round x : ℚ) then round x + 1 else round x - 1) else round x

theorem nearestOdd_odd (x : ℚ) : nearestOdd x % 2 = 1 := by
  unfold nearestOdd
  split_ifs with h h2 <;> omega

theorem abs_nearestOdd_sub_le (x : ℚ) : |(nearestOdd x : ℚ) - x| ≤ 1 := by
  have h := abs_sub_round x
  rw [abs_le] at h ⊢
  unfold nearestOdd
  split_ifs with h1 h2
  · push_cast
    constructor <;> linarith [h.1, h.2]
  · push_cast
    constructor <;> linarith [h.1, h.2]
  · constructor <;> linarith [h.1, h.2]

/-- Relative error of `m_pred = N m₀` against `m = N_calc m₀`. -/
theorem rel_err_le {x : ℚ} (hx : 0 < x) : |(nearestOdd x : ℚ) - x| / x ≤ 1 / x :=
  div_le_div_of_nonneg_right (abs_nearestOdd_sub_le x) hx.le

/-- For `N_calc ≥ 2000` the fractional error is `≤ 1/2000 = 0.05 %`. -/
theorem rel_err_le_of_ge_2000 {x : ℚ} (hx : 2000 ≤ x) : |(nearestOdd x : ℚ) - x| / x ≤ 1 / 2000 := by
  have hx0 : 0 < x := by linarith
  calc |(nearestOdd x : ℚ) - x| / x ≤ 1 / x := rel_err_le hx0
    _ ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) hx

/-- `m₀ = m_μ / 207` with `particle_phys.py`'s muon mass. -/
def m0 : ℚ := pp_mu / 207

theorem m0_value : (0.5104 : ℚ) < m0 ∧ m0 < 0.5105 := by
  norm_num [m0, pp_mu]

/-- Charm, bottom, top, W, Z, H all have `N_calc = m/m₀ ≥ 2000`. -/
theorem heavy_Ncalc_ge_2000 :
    2000 ≤ pp_c / m0 ∧ 2000 ≤ pp_b / m0 ∧ 2000 ≤ pp_t / m0 ∧
    2000 ≤ pp_W / m0 ∧ 2000 ≤ pp_Z / m0 ∧ 2000 ≤ pp_H / m0 := by
  norm_num [m0, pp_mu, pp_c, pp_b, pp_t, pp_W, pp_Z, pp_H]

theorem charm_rel_err_le :
    |(nearestOdd (pp_c / m0) : ℚ) - pp_c / m0| / (pp_c / m0) ≤ 1 / 2000 :=
  rel_err_le_of_ge_2000 heavy_Ncalc_ge_2000.1

/-- `N = 3481` for the tau (script's value `m_τ = 1776.86` MeV). -/
theorem tau_N : nearestOdd (pp_tau / m0) = 3481 := by
  have hodd := nearestOdd_odd (pp_tau / m0)
  have hb := abs_nearestOdd_sub_le (pp_tau / m0)
  have hv : (3480 : ℚ) < pp_tau / m0 ∧ pp_tau / m0 < 3482 := by
    norm_num [m0, pp_mu, pp_tau]
  rw [abs_le] at hb
  obtain ⟨hl, hu⟩ := hv
  have h1 : (nearestOdd (pp_tau / m0) : ℚ) < 3483 := by linarith [hb.2]
  have h2 : (3479 : ℚ) < nearestOdd (pp_tau / m0) := by linarith [hb.1]
  have h1' : nearestOdd (pp_tau / m0) < 3483 := by exact_mod_cast h1
  have h2' : 3479 < nearestOdd (pp_tau / m0) := by exact_mod_cast h2
  have h3 : (nearestOdd (pp_tau / m0) : ℚ) ≥ pp_tau / m0 - 1 := by linarith [hb.1]
  have h4 : (nearestOdd (pp_tau / m0) : ℚ) > 3479 := by linarith
  omega

/-- Charm: `N_calc = 2493.99…`; the script's `nearest_odd` gives 2493.
    (v17 output lists charm as `1247 + 1247 = 2494`; see `ContextData.lean`.) -/
theorem charm_N : nearestOdd (pp_c / m0) = 2493 := by
  have hodd := nearestOdd_odd (pp_c / m0)
  have hb := abs_nearestOdd_sub_le (pp_c / m0)
  have hv : (2493.99 : ℚ) < pp_c / m0 ∧ pp_c / m0 < 2493.995 := by
    norm_num [m0, pp_mu, pp_c]
  rw [abs_le] at hb
  obtain ⟨hl, hu⟩ := hv
  have h1 : (nearestOdd (pp_c / m0) : ℚ) < 2495 := by linarith [hb.2]
  have h2 : (2492 : ℚ) < nearestOdd (pp_c / m0) := by linarith [hb.1]
  have h1' : nearestOdd (pp_c / m0) < 2495 := by exact_mod_cast h1
  have h2' : 2492 < nearestOdd (pp_c / m0) := by exact_mod_cast h2
  omega

end YMEP.OddSpectrum
