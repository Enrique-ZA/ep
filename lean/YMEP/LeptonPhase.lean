import YMEP.LeptonCirculant
import YMEP.KoideQ

namespace YMEP.LeptonPhase

open Real

/-!
# Conditional cyclic Green-drop prescription for the lepton phase

NIST DLMF 24.8.1 supplies the analytic Fourier identity for B₂. This module
checks the polynomial difference and rational coset arithmetic. It does not
formalize the Green operator, the infinite Fourier sum, or vacuum alignment.
The unit-radius circle, division of its Green drop by π, and the identification
of that number with a radian angle are model prescriptions. `phi_Z3_unique`
explicitly assumes that identification. Binary singlet/doublet entropy uses
its separate chosen reference measure. The numerical equality `3φ = 2/3`
does not derive a relation between a holonomy and the Koide mass ratio.
-/

/-- The second Bernoulli polynomial `B₂(x) = x² - x + 1/6`. -/
noncomputable def B2 (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

/-- The regularized Green's function potential drop between 0 and `1/k` on `S¹` for any `k ≠ 0`. -/
theorem B2_diff (k : ℝ) (hk : k ≠ 0) : B2 0 - B2 (1 / k) = (k - 1) / k ^ 2 := by
  unfold B2
  have : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  field_simp
  ring

/-- Exact evaluation of the Green's function potential drop for the `Z₃` cyclic network (`k = 3`). -/
theorem B2_diff_three : B2 0 - B2 (1 / 3) = 2 / 9 := by
  unfold B2
  norm_num

/-- Normalized topological Green's function action cost for a discrete `Z_k` cyclic network on `S¹`. -/
noncomputable def cyclicGreenCost (k : ℝ) : ℝ := (k - 1) / k ^ 2

/-- For `k = 1` (trivial group), the action cost vanishes identically. -/
theorem cyclicGreenCost_one : cyclicGreenCost 1 = 0 := by
  unfold cyclicGreenCost
  norm_num

/-- For `k = 2` (parity split), the action cost is `1/4`. -/
theorem cyclicGreenCost_two : cyclicGreenCost 2 = 1 / 4 := by
  unfold cyclicGreenCost
  norm_num

/-- For `k = 3` (three lepton generations), the cyclic Green's function cost is identically `2/9`. -/
theorem cyclicGreenCost_three : cyclicGreenCost 3 = 2 / 9 := by
  unfold cyclicGreenCost
  norm_num

/-- The Z₃ coset reduction factor `(1 - 1/9)` times the harmonic weight `(3/2)` times `1/6`
    (from `ζ(2)/π² = 1/6`) equals exactly `2/9`. -/
theorem z3_harmonic_sum_identity : (3 / 2 : ℝ) * (1 - 1 / 9 : ℝ) * (1 / 6 : ℝ) = 2 / 9 := by
  norm_num

/-- The prescribed lepton sector phase `φ_Z3` from the `Z₃` boundary Green's function cost. -/
noncomputable def phi_Z3 : ℝ := cyclicGreenCost 3

/-- Theorem: `φ_Z3` is identically equal to `2/9`. -/
theorem phi_Z3_eq : phi_Z3 = 2 / 9 := cyclicGreenCost_three

/-- Positivity of the prescribed lepton phase. -/
theorem phi_Z3_pos : 0 < phi_Z3 := by
  rw [phi_Z3_eq]
  norm_num

/-- Upper bound on the prescribed lepton phase (`φ < 1`). -/
theorem phi_Z3_lt_one : phi_Z3 < 1 := by
  rw [phi_Z3_eq]
  norm_num

/-- The tripling identity: `3 * φ_Z3 = 2/3`. -/
theorem three_phi_Z3 : 3 * phi_Z3 = 2 / 3 := by
  rw [phi_Z3_eq]
  norm_num

/-- The characteristic polynomial phase `3φ` matches the maximum-entropy Koide ratio `Q = 2/3`. -/
theorem three_phi_eq_maxent_Q : 3 * phi_Z3 = 2 / 3 := three_phi_Z3

/-- Evaluation conditional on identifying the phase with the normalized B₂ drop. -/
theorem phi_Z3_unique (φ : ℝ) (h : φ = B2 0 - B2 (1 / 3)) : φ = 2 / 9 := by
  rw [B2_diff_three] at h
  exact h

/-- Lepton electron eigenvalue at the prescribed phase `φ_Z3`. -/
noncomputable def lamE_Z3 : ℝ :=
  1 + √2 * (-Real.cos phi_Z3 / 2 - √3 / 2 * Real.sin phi_Z3)

/-- Lepton muon eigenvalue at the prescribed phase `φ_Z3`. -/
noncomputable def lamM_Z3 : ℝ :=
  1 + √2 * (-Real.cos phi_Z3 / 2 + √3 / 2 * Real.sin phi_Z3)

/-- Lepton tau eigenvalue at the prescribed phase `φ_Z3`. -/
noncomputable def lamT_Z3 : ℝ :=
  1 + √2 * Real.cos phi_Z3

/-- `lamE_Z3` is identically equal to `YMEP.Circ.lamE`. -/
theorem lamE_eq_circ : lamE_Z3 = YMEP.Circ.lamE := by
  unfold lamE_Z3 YMEP.Circ.lamE
  rw [phi_Z3_eq]

/-- `lamM_Z3` is identically equal to `YMEP.Circ.lamM`. -/
theorem lamM_eq_circ : lamM_Z3 = YMEP.Circ.lamM := by
  unfold lamM_Z3 YMEP.Circ.lamM
  rw [phi_Z3_eq]

/-- `lamT_Z3` is identically equal to `YMEP.Circ.lamT`. -/
theorem lamT_eq_circ : lamT_Z3 = YMEP.Circ.lamT := by
  unfold lamT_Z3 YMEP.Circ.lamT
  rw [phi_Z3_eq]

/-- Establish the muon anchor before using any electron closure containing 207.
The raw circulant ratio depends only on the prescribed phase and sector weight. -/
theorem raw_mu_round : round ((lamM_Z3 / lamE_Z3) ^ 2) = 207 := by
  rw [lamM_eq_circ, lamE_eq_circ]
  obtain ⟨h1, h2⟩ := YMEP.Circ.ratio_mu
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

/-- The prescribed phase `phi_Z3` reproduces the certified muon integer `N_μ = 207`. -/
theorem derived_circ_mu {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) :
    206.99 < (lamM_Z3 / lamE_Z3) ^ 2 * (1 + YMEP.Lepton.delta R) ∧
    (lamM_Z3 / lamE_Z3) ^ 2 * (1 + YMEP.Lepton.delta R) < 207.02 := by
  rw [lamM_eq_circ, lamE_eq_circ]
  exact YMEP.Circ.circ_mu h1 h2

/-- The prescribed phase `phi_Z3` reproduces the certified tau integer `N_τ = 3481`. -/
theorem derived_circ_tau {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) :
    3481.2 < (lamT_Z3 / lamE_Z3) ^ 2 * (1 + YMEP.Lepton.delta R) ∧
    (lamT_Z3 / lamE_Z3) ^ 2 * (1 + YMEP.Lepton.delta R) < 3481.7 ∧
    3481.0 < (lamT_Z3 / lamE_Z3) ^ 2 * (1 + YMEP.Lepton.delta R) - YMEP.StrandEq.deltaSlipV false 3481 .fermion ∧
    (lamT_Z3 / lamE_Z3) ^ 2 * (1 + YMEP.Lepton.delta R) - YMEP.StrandEq.deltaSlipV false 3481 .fermion < 3481.4 := by
  rw [lamT_eq_circ, lamE_eq_circ]
  exact YMEP.Circ.circ_tau h1 h2

end YMEP.LeptonPhase
