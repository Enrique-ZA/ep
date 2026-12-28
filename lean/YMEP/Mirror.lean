import YMEP.StrandEquation

/-!
# YMEP.Mirror — mass of the mirror knot `N → −N` (Postulate 4)

sine-Gordon, LonTI lectures arXiv:2211.01186: "soliton and anti-soliton both have the same mass", charges `±1`; charge-conjugation `φ ↦ −φ`
`sgEnergyDensity_neg`.

Statements proved: `mirror_mass_iff`; `deltaFree_neg_arg`; `even_slip_mirror_iff`; `even_slip_mirror_ne`; `anti_table_rule`.
-/

namespace YMEP.Mirror

open YMEP.StrandEq

/-- Equal mass of `(−N, δ')` and `(N, δ)`: either `δ' = −δ` (odd correction) or `δ' = 2N + δ`. -/
theorem mirror_mass_iff {m0 : ℝ} (hm : 0 < m0) (N δ δ' : ℝ) :
    m0 * |-N + δ'| = m0 * |N + δ| ↔ δ' = -δ ∨ δ' = 2 * N + δ := by
  rw [mul_right_inj' hm.ne', abs_eq_abs]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- the FREE offset of the scripts (a function of `|N|`) is even in `N` (for integer `N` cast to ℝ). -/
theorem deltaFree_neg_arg (N : ℝ) (rep : Rep) :
    YMEP.PhaseSlip.deltaSlip 10 YMEP.Lepton.xiB YMEP.Crystal.AF (1.5 * YMEP.Lepton.xiB)
      YMEP.Crystal.phiZak (sectorOf rep) |-N| =
    YMEP.PhaseSlip.deltaSlip 10 YMEP.Lepton.xiB YMEP.Crystal.AF (1.5 * YMEP.Lepton.xiB)
      YMEP.Crystal.phiZak (sectorOf rep) |N| := by
  rw [abs_neg]

/-- with an even correction, `m(−N) = m(N)` iff `N δ = 0`. -/
theorem even_slip_mirror_iff {m0 : ℝ} (hm : 0 < m0) (N δ : ℝ) :
    m0 * |-N + δ| = m0 * |N + δ| ↔ N * δ = 0 := by
  rw [mirror_mass_iff hm]
  constructor
  · rintro (h | h)
    · have : δ = 0 := by linarith
      simp [this]
    · have : N = 0 := by linarith
      simp [this]
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · right; simp [h]
    · left; simp [h]

theorem even_slip_mirror_ne {m0 : ℝ} (hm : 0 < m0) {N δ : ℝ} (hN : N ≠ 0) (hδ : δ ≠ 0) :
    m0 * |-N + δ| ≠ m0 * |N + δ| := by
  rw [Ne, even_slip_mirror_iff hm]
  exact mul_ne_zero hN hδ

/-- the scripts' Table-4 rule `m_anti = m₀|(−N) + (−δ)|` equals the particle mass. -/
theorem anti_table_rule (m0 N δ : ℝ) :
    m0 * |-N + -δ| = m0 * |N + δ| := by
  rw [show -N + -δ = -(N + δ) by ring, abs_neg]

/-! ### The solved form in sine-Gordon (re-search): soliton and antisoliton have the same mass -/

/-- sine-Gordon energy density `φ'²/2 + (1 − cos φ)`. -/
noncomputable def sgEnergyDensity (φ φ' : ℝ) : ℝ := φ' ^ 2 / 2 + (1 - Real.cos φ)

/-- the energy density is invariant under `φ ↦ −φ` (which sends winding `+1` to `−1`): equal soliton and antisoliton energies. -/
theorem sgEnergyDensity_neg (φ φ' : ℝ) : sgEnergyDensity (-φ) (-φ') = sgEnergyDensity φ φ' := by
  unfold sgEnergyDensity
  rw [Real.cos_neg]; ring

end YMEP.Mirror
