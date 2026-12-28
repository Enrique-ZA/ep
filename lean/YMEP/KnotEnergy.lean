import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# YMEP.KnotEnergy — `part.py` (Möbius energy / writhe) and `part2.py` (normal modes)

Statements proved: `mobius_term_nonneg` (`1/r² − 1/a² ≥ 0` for `0 < r ≤ a`); `chord_le_arc`
(chord ≤ cumulative polygon arc); `string_ratio` (`ω_n/ω_1 = n`); `bending_ratio_sq`
(`(ω_n/ω_2)² = n²(n²−1)/12`); `script_range_max_bending` (`9²(9²−1)/12 < 24²`);
`script_range_max_string` (`8 < 207`).
Not formalised: the `min(arc, L − arc)` wrap-around bound and the writhe (Gauss) integral.
-/

namespace YMEP.KnotEnergy

/-! ## part.py -/

/-- One summand of `mobius_energy` without the weights `ds_i ds_j`. -/
noncomputable def mobiusTerm (r a : ℝ) : ℝ := 1 / r ^ 2 - 1 / a ^ 2

theorem mobius_term_nonneg {r a : ℝ} (hr : 0 < r) (hra : r ≤ a) : 0 ≤ mobiusTerm r a := by
  unfold mobiusTerm
  have : 1 / a ^ 2 ≤ 1 / r ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le hra 2)
  linarith

/-- Chord ≤ cumulative polygon arc, for any points in a metric space
    (`s[j] − s[i] = ∑_{k=i}^{j-1} |p_{k+1} − p_k|` in `part.py`). -/
theorem chord_le_arc {E : Type*} [PseudoMetricSpace E] (p : ℕ → E) {i j : ℕ} (h : i ≤ j) :
    dist (p i) (p j) ≤ ∑ k ∈ Finset.Ico i j, dist (p k) (p (k + 1)) :=
  dist_le_Ico_sum_dist p h

/-! ## part2.py -/

/-- `string_modes`: `ω_n = (2π/L) n c_s`. -/
noncomputable def stringMode (L cs : ℝ) (n : ℕ) : ℝ := (2 * Real.pi / L) * n * cs

theorem string_ratio {L cs : ℝ} (hL : L ≠ 0) (hcs : cs ≠ 0) (n : ℕ) :
    stringMode L cs n / stringMode L cs 1 = n := by
  unfold stringMode
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  simp

/-- `ring_bending_modes`: `ω_n = β n √(n²−1)/R²`. -/
noncomputable def bendMode (β R : ℝ) (n : ℕ) : ℝ := β * n * Real.sqrt ((n : ℝ) ^ 2 - 1) / R ^ 2

theorem bending_ratio_sq {β R : ℝ} (hβ : β ≠ 0) (hR : R ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (bendMode β R n / bendMode β R 2) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 12 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h3 : Real.sqrt ((2 : ℕ) ^ 2 - 1 : ℝ) = Real.sqrt 3 := by norm_num
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsn : Real.sqrt ((n : ℝ) ^ 2 - 1) ^ 2 = (n : ℝ) ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold bendMode
  rw [h3]
  have : (β * n * Real.sqrt ((n : ℝ) ^ 2 - 1) / R ^ 2) / (β * ((2 : ℕ) : ℝ) * Real.sqrt 3 / R ^ 2)
      = n * Real.sqrt ((n : ℝ) ^ 2 - 1) / (2 * Real.sqrt 3) := by
    push_cast
    field_simp
  rw [this, div_pow, mul_pow, mul_pow, hsn, hs3sq]
  ring

theorem script_range_max_bending : (9 : ℝ) ^ 2 * (9 ^ 2 - 1) / 12 < 24 ^ 2 := by norm_num

theorem script_range_max_string : ((8 : ℕ) : ℝ) < 207 := by norm_num

end YMEP.KnotEnergy
