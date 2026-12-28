import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# YMEP.AlphaParams — `particle_1.py`, `particle_phys11b.py`, `particle_phys12.py`

* `particle_1.py`: electron `δ_e = δ_QED + δ_BE` and Higgs `δ_H = φ_boson/2π + δ_vertex + δ_friedel` in closed form.
* `particle_phys11b.py`: boundary term anchored at the muon, `pref·(1/N − 1/207)`; electron `= δ_QED + δ_BE`.
* `particle_phys12.py`: `ξ = α(1−απ)`, `φ_Zak = √α·n(1+√α/2)`, `φ_boson = −(n−1)/(n+2)`,
  `δ_PN(N) = −(2/π) arctan(n/N)(1 + α(n+π))`, `σ_e,th = (α/2π)² m₀`, charm `δ = 0`.

Statements proved: `xi_lt_alpha`, `xi_alpha_bounds`; `phiBoson_ten` (`= −3/4`); `deltaPN_neg`,
`deltaPN_gt`; `sigmaTh_alpha_bounds`; `deltaBE_anchor`; `deltaBE_pos_of_lt`; `deltaBE_electron`;
`massFromOffset`.
-/

namespace YMEP.AlphaParams

open Real

/-- `ALPHA = 1/137.035999084`. -/
noncomputable def alpha : ℝ := 1 / 137.035999084

theorem alpha_bounds : 0.0072973 < alpha ∧ alpha < 0.0072974 := by
  unfold alpha; constructor <;> norm_num

/-! ## Parameters from α (phys12) -/

noncomputable def xi (α : ℝ) : ℝ := α * (1 - α * π)

theorem xi_lt_alpha {α : ℝ} (hα : 0 < α) : xi α < α := by
  unfold xi; nlinarith [pi_pos, mul_pos hα hα, mul_pos (mul_pos hα hα) pi_pos]

theorem xi_alpha_bounds : 0.00712 < xi alpha ∧ xi alpha < 0.00714 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  unfold xi
  constructor <;> nlinarith [mul_pos (show (0:ℝ) < alpha by linarith) (show (0:ℝ) < alpha by linarith)]

noncomputable def phiZak (α n : ℝ) : ℝ := sqrt α * n * (1 + sqrt α / 2)

noncomputable def phiBoson (n : ℝ) : ℝ := -(n - 1) / (n + 2)

theorem phiBoson_ten : phiBoson 10 = -3 / 4 := by unfold phiBoson; norm_num

/-- `δ_PN(N) = −(2/π) arctan(n/N)(1 + α(n+π))`. -/
noncomputable def deltaPN (α n N : ℝ) : ℝ := -(2 / π) * arctan (n / N) * (1 + α * (n + π))

theorem deltaPN_neg {α n N : ℝ} (hα : 0 < α) (hn : 0 < n) (hN : 0 < N) : deltaPN α n N < 0 := by
  unfold deltaPN
  have h1 : 0 < arctan (n / N) := arctan_pos.mpr (div_pos hn hN)
  have h2 : 0 < 1 + α * (n + π) := by positivity
  have h3 : 0 < 2 / π := by positivity
  have := mul_pos (mul_pos h3 h1) h2
  linarith [this, show -(2 / π) * arctan (n / N) * (1 + α * (n + π)) = -((2 / π) * arctan (n / N) * (1 + α * (n + π))) by ring]

theorem deltaPN_gt {α n N : ℝ} (hα : 0 < α) (hn : 0 < n) :
    -(1 + α * (n + π)) < deltaPN α n N := by
  unfold deltaPN
  have h1 : arctan (n / N) < π / 2 := arctan_lt_pi_div_two _
  have h1' : 0 ≤ arctan (n / N) ∨ arctan (n / N) < 0 := le_or_gt _ _
  have h2 : 0 < 1 + α * (n + π) := by positivity
  have h3 : (2 / π) * arctan (n / N) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one pi_pos]; linarith
  have h4 : -(2 / π) * arctan (n / N) * (1 + α * (n + π))
      = -((2 / π) * arctan (n / N)) * (1 + α * (n + π)) := by ring
  rw [h4]
  nlinarith

/-- `σ_e,th = (α/2π)² m₀`. -/
noncomputable def sigmaTh (α m0 : ℝ) : ℝ := (α / (2 * π)) ^ 2 * m0

theorem sigmaTh_alpha_bounds :
    1.34e-6 < (alpha / (2 * π)) ^ 2 ∧ (alpha / (2 * π)) ^ 2 < 1.36e-6 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have hpos : 0 < 2 * π := by positivity
  have e1 : 0.0072973 / (2 * 3.15) < alpha / (2 * π) := by
    rw [div_lt_div_iff₀ (by norm_num) hpos]; nlinarith
  have e2 : alpha / (2 * π) < 0.0072974 / (2 * 3.14) := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]; nlinarith
  constructor
  · nlinarith [e1, e2]
  · nlinarith [e1, e2]

/-! ## Electron terms (phys11b, phys12) -/

/-- `δ_QED = (α/2π)(1 − ξ L)`. -/
noncomputable def deltaQED (α ξ L : ℝ) : ℝ := (α / (2 * π)) * (1 - ξ * L)

/-- anchored boundary term `(α/2π) ξ (ln n/2π) (1/N − 1/N_ref)`. -/
noncomputable def deltaBE (α ξ n N Nref : ℝ) : ℝ :=
  (α / (2 * π)) * ξ * (log n / (2 * π)) * (1 / N - 1 / Nref)

theorem deltaBE_anchor (α ξ n N : ℝ) : deltaBE α ξ n N N = 0 := by
  simp [deltaBE]

theorem deltaBE_pos_of_lt {α ξ n N Nref : ℝ} (hα : 0 < α) (hξ : 0 < ξ) (hn : 1 < n)
    (hN : 0 < N) (hlt : N < Nref) : 0 < deltaBE α ξ n N Nref := by
  unfold deltaBE
  have h1 : 0 < log n := log_pos hn
  have h2 : 1 / Nref < 1 / N := one_div_lt_one_div_of_lt hN hlt
  have : 0 < 1 / N - 1 / Nref := by linarith
  positivity

/-- electron (`N = 1`, `N_ref = 207`): `δ_BE = pref · (1 − 1/207)`. -/
theorem deltaBE_electron (α ξ n : ℝ) :
    deltaBE α ξ n 1 207 = (α / (2 * π)) * ξ * (log n / (2 * π)) * (206 / 207) := by
  unfold deltaBE; norm_num

/-- `particle_1.py`/`particle_phys*.py`: observed offset `m/m₀ − N` gives back `m = m₀(N + δ)`. -/
theorem massFromOffset {m0 m N : ℝ} (h : m0 ≠ 0) : m0 * (N + (m / m0 - N)) = m := by
  field_simp; ring

end YMEP.AlphaParams
