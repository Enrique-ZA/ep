import YMEP.LeptonPhase

/-!
# Variational origin of the cyclic Green-drop invariant

RSSET source: Woong Kook, Combinatorial Green's function of a graph and
applications to networks, https://www.math.ucdavis.edu/~saito/data/acha.read.s11/kook-combi-greensf.pdf ,
Theorem 6, Example 2: R(a,b)=m(k-m)/(kw) on a weighted cycle.
Only the two-path current split and its quadratic minimum are transported.
All edge weights here are local and dimensionless. Division by total cycle
length is explicit; mapping that scalar to a radian angle is explicit too.
-/

namespace YMEP.CyclicPhaseReduction

open Real

/-- Unit total current splits between two paths with lengths r and s. -/
noncomputable def dissipation (r s I : ℝ) : ℝ := r * I ^ 2 + s * (1 - I) ^ 2

theorem current_completion {r s : ℝ} (hrs : r + s ≠ 0) (I : ℝ) :
    dissipation r s I = r * s / (r + s) + (r + s) * (I - s / (r + s)) ^ 2 := by
  unfold dissipation
  field_simp
; ring

theorem current_minimum {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (I : ℝ) :
    r * s / (r + s) ≤ dissipation r s I := by
  rw [current_completion (by positivity : r + s ≠ 0)]
  exact le_add_of_nonneg_right (by positivity)

theorem current_attained {r s : ℝ} (hrs : r + s ≠ 0) :
    dissipation r s (s / (r + s)) = r * s / (r + s) := by
  rw [current_completion hrs]
  simp

/-- Adjacent vertices of a k-cycle have paths of lengths 1 and k-1. -/
theorem adjacent_cycle_resistance {k : ℝ} (hk : 1 < k) :
    dissipation 1 (k - 1) ((k - 1) / k) = (k - 1) / k := by
  convert current_attained (r := 1) (s := k - 1) (by linarith : 1 + (k - 1) ≠ 0) using 1 <;> ring_nf

/-- Dividing the attained unit-current cost by the cycle length gives the
same invariant as the Bernoulli Green-drop prescription in the manuscript. -/
theorem normalized_cycle_cost {k : ℝ} (hk : 1 < k) :
    dissipation 1 (k - 1) ((k - 1) / k) / k = YMEP.LeptonPhase.cyclicGreenCost k := by
  rw [adjacent_cycle_resistance hk]
  unfold YMEP.LeptonPhase.cyclicGreenCost
  ring

theorem z3_current_minimum (I : ℝ) : 2 / 3 ≤ dissipation 1 2 I := by
  convert current_minimum (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) I using 1; norm_num

theorem z3_current_attained : dissipation 1 2 (2 / 3) = 2 / 3 := by
  norm_num [dissipation]

theorem z3_normalized_cost : dissipation 1 2 (2 / 3) / 3 = 2 / 9 := by
  rw [z3_current_attained]
  norm_num

theorem normalized_cost_eq_lepton_prescription :
    dissipation 1 2 (2 / 3) / 3 = YMEP.LeptonPhase.phi_Z3 := by
  rw [z3_normalized_cost, YMEP.LeptonPhase.phi_Z3_eq]

/-- Keep the scalar-to-angle coupling separate from the derived scalar.
The manuscript's existing radian prescription is the local choice c=1. -/
noncomputable def inducedAngle (c : ℝ) : ℝ := c * (dissipation 1 2 (2 / 3) / 3)

theorem inducedAngle_formula (c : ℝ) : inducedAngle c = c * (2 / 9) := by
  rw [inducedAngle, z3_normalized_cost]

theorem unit_coupling_recovers_phase : inducedAngle 1 = YMEP.LeptonPhase.phi_Z3 := by
  rw [inducedAngle_formula, one_mul, YMEP.LeptonPhase.phi_Z3_eq]

end YMEP.CyclicPhaseReduction
