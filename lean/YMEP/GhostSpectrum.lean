import YMEP.BallRows
import YMEP.TpcmElementary
import YMEP.PDGInputs

/-!
# YMEP.GhostSpectrum — ghost list, unoccupied sectors, certified ghost masses

Statements proved: `ghostList_odd`, `ghostList_unoccupied`, `ghost_N_mass` (`N = 3, 7, 11, 13, 17`, five decimals), `ghost_between_*`,
`table6_disagrees`.
-/

namespace YMEP.Ghost

open YMEP.BA YMEP.BR

/-- sectors of the thirteen identifications (charm listed by its single-knot `1247`). -/
def occupied : List ℕ := [1, 207, 3481, 5, 9, 183, 1247, 4644, 8195, 338091, 157455, 178651, 245109]

/-- the source script excludes `1, 5, 9, 15` from the odd `N < 90`; the exclusion of `15` has no stated reason (open). -/
def ghostUnoccupied (N : ℕ) : Prop := N % 2 = 1 ∧ N ≠ 1 ∧ N ≠ 5 ∧ N ≠ 9 ∧ N ≠ 15

theorem ghostList_odd : ∀ N ∈ YMEP.Tpcm.ghostList, N % 2 = 1 := by decide

theorem ghostList_unoccupied : ∀ N ∈ YMEP.Tpcm.ghostList, ghostUnoccupied N := by
  unfold ghostUnoccupied; decide

theorem ghostList_disjoint_occupied : ∀ N ∈ YMEP.Tpcm.ghostList, N ∉ occupied := by decide

theorem ghostList_length : YMEP.Tpcm.ghostList.length = 41 := YMEP.Tpcm.ghostList_length

theorem g3_mem : Mem (YMEP.StrandEq.deltaSlipV false 3 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 3) := by
  rw [dsv_free 3 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3

theorem ghost_3_mass : |YMEP.StrandEq.massV m0S false 3 .fermion - ((155597 / 100000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std g3_mem (by decide +kernel)) (by decide +kernel)

theorem g7_mem : Mem (YMEP.StrandEq.deltaSlipV false 7 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 7) := by
  rw [dsv_free 7 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 7

theorem ghost_7_mass : |YMEP.StrandEq.massV m0S false 7 .fermion - ((365782 / 100000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std g7_mem (by decide +kernel)) (by decide +kernel)

theorem g11_mem : Mem (YMEP.StrandEq.deltaSlipV false 11 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 11) := by
  rw [dsv_free 11 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 11

theorem ghost_11_mass : |YMEP.StrandEq.massV m0S false 11 .fermion - ((574534 / 100000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std g11_mem (by decide +kernel)) (by decide +kernel)

theorem g13_mem : Mem (YMEP.StrandEq.deltaSlipV false 13 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 13) := by
  rw [dsv_free 13 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 13

theorem ghost_13_mass : |YMEP.StrandEq.massV m0S false 13 .fermion - ((678468 / 100000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std g13_mem (by decide +kernel)) (by decide +kernel)

theorem g17_mem : Mem (YMEP.StrandEq.deltaSlipV false 17 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 17) := by
  rw [dsv_free 17 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 17

theorem ghost_17_mass : |YMEP.StrandEq.massV m0S false 17 .fermion - ((885638 / 100000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std g17_mem (by decide +kernel)) (by decide +kernel)

/-- all five ghost masses lie strictly between the neighbouring measured Standard Model masses (PDG values of the scripts). -/
theorem ghost_between_3 : (YMEP.PDG.pp_e : ℝ) < YMEP.StrandEq.massV m0S false 3 .fermion ∧
    YMEP.StrandEq.massV m0S false 3 .fermion < (YMEP.PDG.pp_u : ℝ) := by
  have h := ghost_3_mass
  rw [abs_le] at h; norm_num [YMEP.PDG.pp_e, YMEP.PDG.pp_u] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem ghost_between_7 : (YMEP.PDG.pp_u : ℝ) < YMEP.StrandEq.massV m0S false 7 .fermion ∧
    YMEP.StrandEq.massV m0S false 7 .fermion < (YMEP.PDG.pp_d : ℝ) := by
  have h := ghost_7_mass
  rw [abs_le] at h; norm_num [YMEP.PDG.pp_u, YMEP.PDG.pp_d] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem ghost_between_11_13_17 : ∀ N ∈ ({11, 13, 17} : Finset ℕ),
    (YMEP.PDG.pp_d : ℝ) < YMEP.StrandEq.massV m0S false N .fermion ∧
    YMEP.StrandEq.massV m0S false N .fermion < (YMEP.PDG.pp_s : ℝ) := by
  intro N hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl
  · have h := ghost_11_mass
    rw [abs_le] at h; norm_num [YMEP.PDG.pp_d, YMEP.PDG.pp_s] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have h := ghost_13_mass
    rw [abs_le] at h; norm_num [YMEP.PDG.pp_d, YMEP.PDG.pp_s] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have h := ghost_17_mass
    rw [abs_le] at h; norm_num [YMEP.PDG.pp_d, YMEP.PDG.pp_s] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- Table 6 of §9 (`~1.63, ~3.73, ~5.73, ~6.74`) is not the value of the strand equation: each differs from the certified mass by more than `0.01`. -/
theorem table6_disagrees :
    0.01 < |YMEP.StrandEq.massV m0S false 3 .fermion - 1.63| ∧
    0.01 < |YMEP.StrandEq.massV m0S false 7 .fermion - 3.73| ∧
    0.01 < |YMEP.StrandEq.massV m0S false 11 .fermion - 5.73| ∧
    0.01 < |YMEP.StrandEq.massV m0S false 13 .fermion - 6.74| := by
  have h3 := ghost_3_mass; have h7 := ghost_7_mass; have h11 := ghost_11_mass; have h13 := ghost_13_mass
  rw [abs_le] at h3 h7 h11 h13
  norm_num at h3 h7 h11 h13
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_abs]; right; linarith [h3.1, h3.2]
  · rw [lt_abs]; right; linarith [h7.1, h7.2]
  · rw [lt_abs]; left; linarith [h11.1, h11.2]
  · rw [lt_abs]; left; linarith [h13.1, h13.2]

end YMEP.Ghost
