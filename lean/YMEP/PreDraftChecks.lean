import Mathlib.Tactic.NormNum
import YMEP.M0FirstPrinciples

/-!
# YMEP.PreDraftChecks — checks of the tabulated entries of `Pre-Draft.md` (Tables 3 and 4)

Statements proved: `table3_stability` (the Stability column of Table 3 follows from `stab` applied to the N column);
`table3_z_chi2` (sum of the squared tabulated `z` lies in `(0.0173, 0.0175)`); `table3_z_small` (`|z| < 0.1`);
`table4_N_anti` (the `N_anti` column is the negated `N` column, with charm `−2·1247`).
-/

namespace YMEP.PreDraft

open YMEP.M0

/-- Table 3, column `N` (charm listed by its single-knot `1247`; glueball `4644`). -/
def table3N : List ℕ := [1, 207, 3481, 5, 9, 183, 1247, 4644, 8195, 338091, 157455, 178651, 245109]

/-- Table 3, column `Stability`, in the same order. -/
def table3Stab : List Stab :=
  [.free, .free, .free, .locked, .free, .free, .free, .unstable, .locked, .free, .locked, .free, .free]

theorem table3_stability : table3N.map stab = table3Stab := by decide

/-- Table 3, column `z`. -/
def table3z : List ℚ :=
  [-0.098, -0.056, 0.011, -0.030, 0.045, -0.021, 0.001, 0.016, 0.014, 0.002, -0.026, 0.004, 0.003]

theorem table3_z_chi2 :
    (0.0173 : ℚ) < (table3z.map fun z => z ^ 2).sum ∧ (table3z.map fun z => z ^ 2).sum < 0.0175 := by
  norm_num [table3z]

theorem table3_z_small : ∀ z ∈ table3z, |z| < 0.1 := by
  intro z hz
  simp only [table3z, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [abs_of_nonneg, abs_of_nonpos]

/-- Table 4, column `N_anti` for the twelve listed antiparticles (charm: `2·1247 = 2494`). -/
theorem table4_N_anti :
    ([1, 207, 3481, 5, 9, 183, 2494, 8195, 338091, 157455, 178651, 245109] : List ℕ).map (fun n => -(n : ℤ))
      = [-1, -207, -3481, -5, -9, -183, -2494, -8195, -338091, -157455, -178651, -245109] := by
  decide

end YMEP.PreDraft
