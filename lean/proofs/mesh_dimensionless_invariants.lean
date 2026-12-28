import proofs.mesh_convergence
import proofs.mesh_ab_shell_growth

/-!
# Dimensionless convergence on one explicit AB mesh

All geometric objects in this module use `MeshABShell.site`, including the
finite strands whose unrestricted vertex-choice walks tend to e. The shell
readout and strand readout therefore refer to the same indexed point family.

norm homogeneity and finite
function-space cardinality:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Module/Basic.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/BigOperators.html
-/

open Real Filter
open scoped Topology

namespace MeshDimensionless

theorem basal_norm_compat (q r : ℤ) :
    ‖MeshABShell.site q r 0‖^2 =
      ScorecardMesh.normSq (ScorecardMesh.hcpBasis q r 0) := by
  rw [MeshABShell.site_norm_sq, ScorecardMesh.hcpBasis_basal_norm]
  norm_num
  ring

/-- Normalization by the edge length preserves the forced six-index seed. -/
theorem basal_seed (a : ℝ) (ha : 0 < a) (q r : ℤ) :
    ‖a • MeshABShell.site q r 0‖^2 / a^2 = 1 ↔ (q,r) ∈ ScorecardMesh.basalSix := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne'), basal_norm_compat]
  exact ScorecardMesh.basal_unit_iff q r

noncomputable def strand (a : ℝ) (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  (Finset.range m).image (fun j : ℕ => a • MeshABShell.site j 0 0)

theorem strand_card (a : ℝ) (ha : 0 < a) (m : ℕ) : (strand a m).card = m := by
  classical
  rw [strand, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  simpa [MeshABShell.site, ha.ne'] using hx

/-- An n-step unrestricted choice sequence on an actual finite AB strand. -/
noncomputable def walks (a : ℝ) (m n : ℕ) : ℕ := by
  classical
  exact Fintype.card (Fin n → {p // p ∈ strand a m})

theorem walks_eq (a : ℝ) (ha : 0 < a) (m n : ℕ) : walks a m n = m^n := by
  classical
  simp [walks, strand_card a ha m]

theorem walk_ratio_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (walks a (n+1) n : ℝ)/(walks a n n : ℝ))
      atTop (𝓝 (Real.exp 1)) := by
  simpa only [walks_eq a ha, ScorecardMesh.walkCount_eq] using
    ScorecardMesh.walkCount_ratio_tendsto_eulerE

/-- The central theorem: a fixed AB site family supplies a forced seed and
two scale-independent convergent readouts. No uniqueness across meshes or
nearest-neighbour restriction on the unrestricted walks is asserted. -/
theorem mesh_dimensionless_convergence (a : ℝ) (ha : 0 < a) :
    (∀ q r : ℤ, ‖a • MeshABShell.site q r 0‖^2/a^2 = 1 ↔
      (q,r) ∈ ScorecardMesh.basalSix) ∧
    (∀ m n : ℕ, walks a m n = m^n) ∧
    (∀ R : ℕ, MeshABShell.scaledShell a R = MeshABShell.shell R) ∧
    Tendsto (fun n => (walks a (n+1) n : ℝ)/(walks a n n : ℝ))
      atTop (𝓝 (Real.exp 1)) ∧
    Tendsto (fun R : ℕ => log (1/((MeshABShell.scaledShell a R).card:ℝ))/log (R:ℝ))
      atTop (𝓝 (-2)) := by
  exact ⟨basal_seed a ha, walks_eq a ha, MeshABShell.scaledShell_eq a ha,
    walk_ratio_tendsto a ha, MeshABShell.scaled_inverse_shell_exponent a ha⟩

end MeshDimensionless

#print axioms MeshDimensionless.basal_norm_compat
#print axioms MeshDimensionless.basal_seed
#print axioms MeshDimensionless.strand_card
#print axioms MeshDimensionless.walks_eq
#print axioms MeshDimensionless.walk_ratio_tendsto
#print axioms MeshDimensionless.mesh_dimensionless_convergence
