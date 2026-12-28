import YMEP.BallRows
import YMEP.PreDraftChecks
import YMEP.StatsV2
import YMEP.MeshIntegers
import YMEP.GhostSpectrum
import YMEP.Mirror
import YMEP.TpcmElementary

/-!
# YMEP.V2Checks — the tables of `Pre-Draft-v2.md` against the certified values (row #16)

Every statement compares a number printed in the draft with a Lean-certified value (`BallRows`, `StatsV2`, `MeshIntegers`, `GhostSpectrum`, `Mirror`).
Where the printed cell and the certified value agree to the printed precision the theorem says so; where they differ, the theorem states the
difference (nothing is adjusted).  The draft and v1 Lean are untouched.

Agreement: Table 1 (integers, both routes); Table 2 (classes); Table 3 `N`, stability, and 10 of 13 `δ`, all 13 `m_pred`, 12 of 13 `z`; Table 5 rows A and B
(`BF`, `ΔBIC`; `ΔAICc` of row A); Table C.3 ghost masses; Table C1 internally (with `M0 = 0.51043`).
Differences (proved): Table 3 `δ` of strange / bottom / W (they are the formulas at other `ξ`, see `HandTypedDeltas`); Table 3 `z` of bottom (`0.014` vs
`0.0208`); Table 3's `δ` and `m_pred` cells for bottom and W belong to different `ξ`; Table 4 `m_pred` for seven rows (the mirror rule gives equality with
Table 3, `Mirror.anti_table_rule`); Table 5 `ΔAICc` of row B (`−21.99` is the `ΔAIC`, the `ΔAICc` is `−21.58`); Table 6 (§9) masses.
-/

namespace YMEP.V2Checks

open YMEP.BA YMEP.BR YMEP.StrandEq

theorem close_trans {x q p e h : ℝ} (h1 : |x - q| ≤ e) (h2 : |q - p| ≤ h) : |x - p| ≤ e + h := by
  calc |x - p| = |(x - q) + (q - p)| := by ring_nf
    _ ≤ |x - q| + |q - p| := abs_add_le _ _
    _ ≤ e + h := add_le_add h1 h2

theorem far_trans {x q p e d : ℝ} (h1 : |x - q| ≤ e) (h2 : e + d < |q - p|) : d < |x - p| := by
  have : |q - p| ≤ |x - q| + |x - p| := by
    calc |q - p| = |(q - x) + (x - p)| := by ring_nf
      _ ≤ |q - x| + |x - p| := abs_add_le _ _
      _ = |x - q| + |x - p| := by rw [abs_sub_comm q x]
  linarith

/-! ### Table 1 and Table 2 -/

theorem table1_integers : (3, 1, 3 + 1 + 7, YMEP.M0.conformalDim 3, YMEP.M0.conformalDim 4, 10 ^ 3) = YMEP.MeshInt.m0Integers :=
  YMEP.MeshInt.hopf_tuple_eq_mesh_tuple

theorem table1_mesh_route : (YMEP.MeshInt.meshReadouts.spatial, YMEP.MeshInt.meshReadouts.linking, YMEP.MeshInt.meshReadouts.bond,
    YMEP.MeshInt.meshReadouts.conf1, YMEP.MeshInt.meshReadouts.conf2, YMEP.MeshInt.meshReadouts.volume) = YMEP.MeshInt.m0Integers :=
  YMEP.MeshInt.mesh_tuple_eq_m0_integers

/-- Table 2: even `N` unstable; odd `N`: LOCKED iff `N ≡ 5 (mod 10)`, otherwise FREE (checked for all `N < 600`; the general statement is `table2_all`). -/
theorem table2_classes : ∀ N < 600,
    (N % 2 = 0 → YMEP.M0.stab N = .unstable) ∧ (N % 2 = 1 → N % 10 = 5 → YMEP.M0.stab N = .locked) ∧
    (N % 2 = 1 → N % 10 ≠ 5 → YMEP.M0.stab N = .free) := by decide +kernel

theorem table2_all (N : ℕ) : YMEP.M0.stab N = .locked ↔ (N % 2 = 1 ∧ YMEP.M0.alexander N YMEP.M0.zeta10 = 0) :=
  YMEP.M0.stab_locked_iff N

/-! ### Table 3: `N` and stability (v1 Lean), `δ`, `m_pred`, `z` (certified) -/

theorem table3_N_stab : YMEP.PreDraft.table3N.map YMEP.M0.stab = YMEP.PreDraft.table3Stab := YMEP.PreDraft.table3_stability

theorem t3_electron_delta : |YMEP.StrandEq.deltaSlipV false 1 .fermion - ((1120 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := electron_delta

theorem t3_electron_mass : |YMEP.StrandEq.massV m0S false 1 .fermion - ((510998 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((1/10^5 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((1/10^5 : ℚ) : ℝ)) electron_mass (by norm_num)

theorem t3_muon_delta : |YMEP.StrandEq.deltaSlipV false 207 .fermion - ((0 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := muon_delta

theorem t3_muon_mass : |YMEP.StrandEq.massV m0S false 207 .fermion - ((1056583 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((1/10^5 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((1/10^5 : ℚ) : ℝ)) muon_mass (by norm_num)

theorem t3_tau_delta : |YMEP.StrandEq.deltaSlipV false 3481 .fermion - ((266476 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := tau_delta

theorem t3_tau_mass : |YMEP.StrandEq.massV m0S false 3481 .fermion - ((177693 / 100 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^3 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^3 : ℚ) : ℝ)) tau_mass (by norm_num)

theorem t3_up_delta : |YMEP.StrandEq.deltaSlipV false 5 .fermion - ((-772425 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := up_delta

theorem t3_up_mass : |YMEP.StrandEq.massV m0S false 5 .fermion - ((21579 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((1/10^5 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((1/10^5 : ℚ) : ℝ)) up_mass (by norm_num)

theorem t3_down_delta : |YMEP.StrandEq.deltaSlipV false 9 .fermion - ((214224 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := down_delta

theorem t3_down_mass : |YMEP.StrandEq.massV m0S false 9 .fermion - ((47032 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((1/10^5 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((1/10^5 : ℚ) : ℝ)) down_mass (by norm_num)

theorem t3_strange_delta_differs : (1 / 10 ^ 5 : ℝ) < |YMEP.StrandEq.deltaSlipV false 183 .fermion - ((147799 / 1000000 : ℚ) : ℝ)| :=
  far_trans (d := 1 / 10 ^ 5) strange_delta (by norm_num)

theorem t3_strange_mass : |YMEP.StrandEq.massV m0S false 183 .fermion - ((93484 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^4 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^4 : ℚ) : ℝ)) strange_mass (by norm_num)

theorem t3_charm_mass : |YMEP.StrandEq.massV m0S true 1247 .fermion - ((127300 / 100 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^3 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^3 : ℚ) : ℝ)) charm_mass (by norm_num)

theorem t3_glueball_delta : |YMEP.StrandEq.deltaSlipV false 4644 .boson - ((94416 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := glueball_delta

theorem t3_glueball_mass : |YMEP.StrandEq.massV m0S false 4644 .boson - ((237047 / 100 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^3 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^3 : ℚ) : ℝ)) glueball_mass (by norm_num)

theorem t3_bottom_delta_differs : (1 / 10 ^ 5 : ℝ) < |YMEP.StrandEq.deltaSlipV false 8195 .fermion - ((291949 / 1000000 : ℚ) : ℝ)| :=
  far_trans (d := 1 / 10 ^ 5) bottom_delta (by norm_num)

theorem t3_bottom_mass : |YMEP.StrandEq.massV m0S false 8195 .fermion - ((418315 / 100 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^3 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^3 : ℚ) : ℝ)) bottom_mass (by norm_num)

theorem t3_top_delta : |YMEP.StrandEq.deltaSlipV false 338091 .fermion - ((-294124 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := top_delta

theorem t3_top_mass : |YMEP.StrandEq.massV m0S false 338091 .fermion - ((1725705 / 10 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^2 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^2 : ℚ) : ℝ)) top_mass (by norm_num)

theorem t3_W_delta_differs : (1 / 10 ^ 5 : ℝ) < |YMEP.StrandEq.deltaSlipV false 157455 .boson - ((80615 / 1000000 : ℚ) : ℝ)| :=
  far_trans (d := 1 / 10 ^ 5) W_delta (by norm_num)

theorem t3_W_mass : |YMEP.StrandEq.massV m0S false 157455 .boson - ((803689 / 10 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^2 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^2 : ℚ) : ℝ)) W_mass (by norm_num)

theorem t3_Z_delta : |YMEP.StrandEq.deltaSlipV false 178651 .boson - ((-423256 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := Z_delta

theorem t3_Z_mass : |YMEP.StrandEq.massV m0S false 178651 .boson - ((91188 / 1 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^2 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^2 : ℚ) : ℝ)) Z_mass (by norm_num)

theorem t3_Higgs_delta : |YMEP.StrandEq.deltaSlipV false 245109 .boson - ((426336 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) := Higgs_delta

theorem t3_Higgs_mass : |YMEP.StrandEq.massV m0S false 245109 .boson - ((1251104 / 10 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) + ((5/10^2 : ℚ) : ℝ) :=
  close_trans (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (h := ((5/10^2 : ℚ) : ℝ)) Higgs_mass (by norm_num)

/-- Table 3 `z` column: twelve printed values equal the certified `z` to three decimals (the `BallRows.*_z` theorems are stated at exactly the printed
values); only bottom differs, `0.014` printed against `0.021` certified. -/
theorem t3_bottom_z_differs :
    (5 / 10 ^ 3 : ℝ) < |(YMEP.StrandEq.massV m0S false 8195 .fermion - (((4183 : ℚ)) : ℝ)) /
      (YMEP.Strand.sigmaEff (((7 : ℚ)) : ℝ) ((relQ : ℝ) * m0S) (((8195 : ℚ)) : ℝ)) - (((14 / 1000 : ℚ)) : ℝ)| :=
  far_trans (d := 5 / 10 ^ 3) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) (by simpa using bottom_z) (by norm_num)

/-- the printed `z` values of v1 Lean (`table3z`) differ from the certified in exactly one entry. -/
theorem table3z_bottom_entry : YMEP.PreDraft.table3z[8]! = (14 : ℚ) / 1000 := by
  norm_num [YMEP.PreDraft.table3z]

/-! ### Table 3 is internally inconsistent for bottom and W (printed `δ` against printed `m_pred`, both at the script `m₀`) -/

theorem m0S_tight : |m0S - ((510426609 / 10 ^ 9 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 8 : ℚ) : ℝ) :=
  bound_of_mem mem_m0S (by decide +kernel)

theorem t3_bottom_row_inconsistent :
    (4 / 100 : ℝ) < |m0S * (8195 + (((291949 / 10 ^ 6 : ℚ)) : ℝ)) - 4183.15| := by
  have h := m0S_tight
  rw [abs_le] at h
  have e : (((291949 / 10 ^ 6 : ℚ)) : ℝ) = 291949 / 10 ^ 6 := by norm_num
  rw [e]
  push_cast at h
  rw [lt_abs]; right
  nlinarith [h.1, h.2]

theorem t3_W_row_inconsistent :
    (2 / 10 : ℝ) < |m0S * (157455 + (((80615 / 10 ^ 6 : ℚ)) : ℝ)) - 80368.9| := by
  have h := m0S_tight
  rw [abs_le] at h
  have e : (((80615 / 10 ^ 6 : ℚ)) : ℝ) = 80615 / 10 ^ 6 := by norm_num
  rw [e]
  push_cast at h
  rw [lt_abs]; left
  nlinarith [h.1, h.2]

/-! ### Table 4 -/

/-- the mirror rule (`m₀|−N − δ| = m₀|N + δ|`) holds exactly, so every Table 4 `m_pred` must equal the Table 3 value. -/
theorem t4_rule (m0 N δ : ℝ) : m0 * |-N + -δ| = m0 * |N + δ| := YMEP.Mirror.anti_table_rule m0 N δ

/-- with the even (`|N|`-based) FREE offset, the literal `m(−N)` differs from `m(N)` whenever `Nδ ≠ 0`. -/
theorem t4_literal_free_differs {m0 N δ : ℝ} (hm : 0 < m0) (hN : N ≠ 0) (hδ : δ ≠ 0) :
    m0 * |-N + δ| ≠ m0 * |N + δ| := YMEP.Mirror.even_slip_mirror_ne hm hN hδ

theorem t4_tau_differs : (2 / 10 ^ 2 : ℝ) < |YMEP.StrandEq.massV m0S false 3481 .fermion - 1776.91| :=
  far_trans (d := 2 / 10 ^ 2) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using tau_mass) (by norm_num)

theorem t4_down_differs : (1 / 10 ^ 3 : ℝ) < |YMEP.StrandEq.massV m0S false 9 .fermion - 4.7020| :=
  far_trans (d := 1 / 10 ^ 3) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using down_mass) (by norm_num)

theorem t4_bottom_differs : (4 / 10 ^ 2 : ℝ) < |YMEP.StrandEq.massV m0S false 8195 .fermion - 4183.10| :=
  far_trans (d := 4 / 10 ^ 2) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using bottom_mass) (by norm_num)

theorem t4_top_differs : (9 / 10 ^ 2 : ℝ) < |YMEP.StrandEq.massV m0S false 338091 .fermion - 172570.4| :=
  far_trans (d := 9 / 10 ^ 2) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using top_mass) (by norm_num)

theorem t4_W_differs : (5 / 10 : ℝ) < |YMEP.StrandEq.massV m0S false 157455 .boson - 80369.4| :=
  far_trans (d := 5 / 10) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using W_mass) (by norm_num)

theorem t4_Z_differs : (4 / 10 : ℝ) < |YMEP.StrandEq.massV m0S false 178651 .boson - 91188.5| :=
  far_trans (d := 4 / 10) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using Z_mass) (by norm_num)

theorem t4_Higgs_differs : (7 / 10 ^ 2 : ℝ) < |YMEP.StrandEq.massV m0S false 245109 .boson - 125110.3| :=
  far_trans (d := 7 / 10 ^ 2) (e := ((5 / 10 ^ 5 : ℚ) : ℝ)) (by simpa using Higgs_mass) (by norm_num)

/-! ### Table 5 (parameters `n = 12`, `k_null = 12`, `χ² = 0.017474`) -/

theorem t5_A : YMEP.ModelSelection.aicc 0.017474 0 12 - 2 * 12 = -23.982526 := YMEP.StatsV2.rowA_dAICc

theorem t5_A_bf : (2959000 : ℝ) ≤ YMEP.ModelSelection.bf 0.017474 0 12 12 ∧ YMEP.ModelSelection.bf 0.017474 0 12 12 ≤ 2985984 :=
  YMEP.StatsV2.rowA_bf

theorem t5_B_bf : (8.54e5 : ℝ) ≤ YMEP.ModelSelection.bf 0.017474 1 12 12 ∧ YMEP.ModelSelection.bf 0.017474 1 12 12 ≤ 8.62e5 :=
  YMEP.StatsV2.rowB_bf

/-- Table 5 row B prints `ΔAICc = −21.99`: that is the `ΔAIC` (`−21.9825`); the `ΔAICc` is `−21.5825`. -/
theorem t5_B_aicc_column_is_aic :
    (0.017474 : ℚ) + 2 * 1 - 2 * 12 = -21.982526 ∧ |(-21.99 : ℝ) - (-21.982526)| < 0.01 ∧ 0.4 < |(-21.99 : ℝ) - (-21.582526)| := by
  refine ⟨YMEP.StatsV2.rowB_dAIC, ?_, ?_⟩ <;> norm_num [abs_of_nonneg, abs_of_nonpos]

/-! ### Table 6 (§9) and C.3 -/

alias t6_disagrees := YMEP.Ghost.table6_disagrees

/-! ### Table C1 (`M₀ = 0.51043`): internal consistency, printed `m/m₀` times `0.51043` equals printed `m_pred` to the printed digits -/

theorem c1_internal :
    |(0.51043 : ℝ) * 1.0011 - 0.5110| ≤ 5e-5 ∧ |(0.51043 : ℝ) * 207.0000 - 105.659| ≤ 5e-4 ∧ |(0.51043 : ℝ) * 3481.2665 - 1776.94| ≤ 5e-3 ∧
    |(0.51043 : ℝ) * 4.2276 - 2.1579| ≤ 5e-5 ∧ |(0.51043 : ℝ) * 9.2142 - 4.7032| ≤ 5e-5 ∧ |(0.51043 : ℝ) * 183.1478 - 93.484| ≤ 5e-4 ∧
    |(0.51043 : ℝ) * 2494.0000 - 1273.01| ≤ 5e-3 ∧ |(0.51043 : ℝ) * 8195.2919 - 4183.12| ≤ 5e-3 ∧ |(0.51043 : ℝ) * 338090.7059 - 172571.6| ≤ 5e-2 ∧
    |(0.51043 : ℝ) * 157455.0806 - 80369.8| ≤ 5e-2 ∧ |(0.51043 : ℝ) * 178650.5767 - 91188.6| ≤ 5e-2 ∧ |(0.51043 : ℝ) * 245109.4263 - 125111.2| ≤ 5e-2 := by
  norm_num [abs_le]

/-- Table C1 uses `M₀ = 0.51043`, Table 3 the script `m₀ = 0.510426609…`: the offset moves `m_pred` of the top by more than `1 MeV`. -/
theorem c1_vs_table3_m0 : (3 / 10 ^ 6 : ℝ) < 0.51043 - m0S ∧ 0.51043 - m0S < (4 / 10 ^ 6 : ℝ) := by
  have h := m0S_tight
  rw [abs_le] at h
  push_cast at h
  constructor <;> nlinarith [h.1, h.2]

end YMEP.V2Checks
