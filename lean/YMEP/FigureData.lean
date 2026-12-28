import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YMEP.AlphaParams
import YMEP.ScanCPort

/-!
# YMEP.FigureData — `figures_particles.py`

Five figures: residual bars (`residuals.dat`), spectrum (`spectrum.dat`), δ_slip anatomy (hard-coded
constants `α = 0.00729735`, `ξ = 0.00713`, `ν = 0.0713`, `C = 21.98`, `A = 0.58613`, `k_F = 0.010695`,
`φ = 0.89073`), coefficient scan (`scan_*_clean.dat`, `c_min = 2.8480`, `χ²_min = 0.017344`, parabola
`A = 330`), bootstrap histogram (`chi2_obs = 0.017474`); `check_overlaps` tests rectangle overlap.

Statements proved: `nu_eq`, `kF_eq`; `alpha_hardcoded_close`; `C_hardcoded_vs_xi` (π/(2·10·0.00713) vs
π/(2·10·0.007146) vs 21.98); `Alex_py_eq_c`; `curvature_comment`, `curvature_ratio`; `c1sig`;
`oddRange_card`; `stem_card`; `labels_card`; `Box.overlaps_comm`.
-/

namespace YMEP.Figures

open Real

set_option maxRecDepth 4000

theorem nu_eq : (0.0713 : ℝ) = 10 * 0.00713 := by norm_num
theorem kF_eq : (0.010695 : ℝ) = 1.5 * 0.00713 := by norm_num

theorem alpha_hardcoded_close : |(0.00729735 : ℝ) - YMEP.AlphaParams.alpha| < 1e-8 := by
  unfold YMEP.AlphaParams.alpha
  rw [abs_lt]; constructor <;> norm_num

/-- `C = π/(2·10·ξ)`: at `ξ = 0.00713` it is `≈ 22.03`, at `ξ = 0.007146` it is `≈ 21.98`. -/
theorem C_hardcoded_vs_xi :
    22.02 < π / (2 * 10 * 0.00713) ∧ π / (2 * 10 * 0.00713) < 22.04 ∧
    21.97 < π / (2 * 10 * 0.007146) ∧ π / (2 * 10 * 0.007146) < 21.99 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- both forms of the Alexander magnitude (`figures_particles.py` and the C code) coincide. -/
theorem Alex_py_eq_c (x : ℝ) :
    sqrt ((1 + cos x) ^ 2 + sin x ^ 2) / 2 = sqrt ((1 + cos x) / 2) := by
  rw [YMEP.ScanC.alexander_abs_py, YMEP.ScanC.alexander_abs_eq]

/-- the comment in `fig_coeffscan`: `(0.01755 − 0.01734)/0.008² = 3.28125`. -/
theorem curvature_comment : ((0.01755 : ℝ) - 0.01734) / 0.008 ^ 2 = 3.28125 := by norm_num

/-- the coded `A = 330` is `100.57…` times that quotient. -/
theorem curvature_ratio : (100 : ℝ) < 330 / 3.28125 ∧ (330 : ℝ) / 3.28125 < 101 := by
  constructor <;> norm_num

/-- `c_1σ = √(1/A)` with `A = 330`. -/
theorem c1sig : (0.0549 : ℝ) < sqrt (1 / 330) ∧ sqrt (1 / 330) < 0.0551 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `np.arange(1, 501, 2)` has 250 entries; `range(1, 102, 2)` has 51; the label dict has 12 keys. -/
theorem oddRange_card : ((List.range 501).filter fun n => n % 2 = 1).length = 250 := by decide
theorem stem_card : ((List.range 102).filter fun n => n % 2 = 1).length = 51 := by decide
theorem labels_card : ([1, 5, 9, 183, 207, 3481, 1247, 8195, 338091, 157455, 178651, 245109] : List ℕ).length = 12 := by
  decide

/-- axis-aligned rectangle overlap (`Bbox.overlaps`). -/
structure Box where
  x0 : ℝ
  x1 : ℝ
  y0 : ℝ
  y1 : ℝ

def Box.overlaps (a b : Box) : Prop := a.x0 < b.x1 ∧ b.x0 < a.x1 ∧ a.y0 < b.y1 ∧ b.y0 < a.y1

theorem Box.overlaps_comm (a b : Box) : a.overlaps b ↔ b.overlaps a := by
  unfold Box.overlaps
  tauto

end YMEP.Figures
