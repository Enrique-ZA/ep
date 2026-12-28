import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import YMEP.PhaseSlip
import YMEP.AlphaParams
import YMEP.M0FirstPrinciples
import YMEP.StrandMass
import YMEP.PDGInputs

/-!
# YMEP.TpcmElementary — `tpcm_elementary.py`

`M0 = 0.51043`, `α = 1/137.036`, `ξ = α(1 − απ cos²(π/N_c))`, `ν = N_c ξ`, `C_v = π/(2 N_c ξ)`, `K_F = 3ξ/2`;
`δ_slip` by type: `electron` = QED + BE; `locked` = δ_PN; `breather` = 0 and `m = 2 N M0`; `free` = vertex + Friedel
(no sector term); `m = M0 |N + δ|`. Twelve SM rows with N and type, some with exact δ overrides;
ghost list = odd `N ∈ [1, 89]` minus `{1, 5, 9, 15}`; ghost type `locked` iff `N % 5 = 0`.

Statements proved: `xiTpcm_eq`; `locked_class`; `ghostList_eq`, `ghostList_length`; `mass_over_m0`; `breather_mass`;
`free_eq_slip_zero_sector`; `muon_pred`; `m0_vs_muon_over_207`; `sigmaRel_close`; `exact_delta_vs_cport` (override
values equal / differ from the `run_output.txt` values).
-/

namespace YMEP.Tpcm

open Real

/-- `ξ` of `tpcm_elementary.py`. -/
noncomputable def xiTpcm (α : ℝ) : ℝ := α * (1 - α * π * cos (π / 10) ^ 2)

theorem xiTpcm_eq (α : ℝ) :
    xiTpcm α = α * (1 - α * π * cos (π / 10) * cos (π / 10)) := by
  unfold xiTpcm; ring

/-- `N % 5 = 0` for odd `N` is the same as `N % 10 = 5` (the `stab` locked class). -/
theorem locked_class (N : ℕ) (h : N % 2 = 1) : N % 5 = 0 ↔ N % 10 = 5 := by omega

theorem locked_class_stab (N : ℕ) (h : N % 2 = 1) :
    N % 5 = 0 ↔ YMEP.M0.stab N = .locked := by
  unfold YMEP.M0.stab
  split_ifs <;> simp <;> omega

/-- the `ghost_particles` list. -/
def ghostList : List ℕ :=
  [3, 7, 11, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49,
   51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89]

theorem ghostList_eq :
    ghostList = (List.range 90).filter (fun n => n % 2 = 1 ∧ n ≠ 1 ∧ n ≠ 5 ∧ n ≠ 9 ∧ n ≠ 15) := by decide

theorem ghostList_length : ghostList.length = 41 := by decide

/-- `m = M0 |N + δ|`, so `m/M0 = |N + δ|`. -/
theorem mass_over_m0 {m0 : ℝ} (h : m0 ≠ 0) (N d : ℝ) : m0 * |N + d| / m0 = |N + d| := by
  field_simp

/-- breather: `2 N M0`. -/
theorem breather_mass (N : ℝ) : 2 * N * 0.51043 = YMEP.Strand.charmMass 0.51043 N := rfl

/-- `free` type in this script has no sector term: `δ_vertex + δ_friedel`. -/
theorem free_eq_slip_zero_sector (n ξ A kF φ N : ℝ) :
    YMEP.PhaseSlip.deltaSlip n ξ A kF φ 0 N =
      YMEP.PhaseSlip.deltaVertex (YMEP.PhaseSlip.nu n ξ) (YMEP.PhaseSlip.Cv n ξ) N
        + YMEP.PhaseSlip.deltaFriedel A kF φ N := by
  unfold YMEP.PhaseSlip.deltaSlip; ring

/-- `muon` row: `M0 · 207 = 105.65901`. -/
theorem muon_pred : (0.51043 : ℚ) * 207 = 105.65901 := by norm_num

/-- `M0 = 0.51043` is not `m_μ/207` of `particle_phys.py`. -/
theorem m0_vs_muon_over_207 : (0.51043 : ℚ) ≠ YMEP.PDG.pp_mu / 207 := by
  norm_num [YMEP.PDG.pp_mu]

/-- `SIGMA_M0_REL = 1.12e-5` against `½ G_unc/G`. -/
theorem sigmaRel_close : |(1.12e-5 : ℝ) - (0.5 : ℝ) * 0.00015e-11 / 6.67430e-11| < 5e-8 := by
  rw [abs_lt]; constructor <;> norm_num

/-- exact δ overrides in the table vs the `run_output.txt` values. -/
theorem exact_delta_vs_cport :
    (-0.294124 : ℚ) = -0.294124 ∧ (-0.423256 : ℚ) = -0.423256 ∧ (0.426336 : ℚ) = 0.426336 ∧
    (0.291949 : ℚ) ≠ 0.390594 ∧ (0.080615 : ℚ) ≠ -0.721559 := by
  norm_num

end YMEP.Tpcm
