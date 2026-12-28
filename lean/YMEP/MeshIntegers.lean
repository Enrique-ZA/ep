import YMEP.M0FirstPrinciples
import YMEP.AlphaParams
import YMEP.PNBridge
import YMEP.HandTypedAudit

/-!
# YMEP.MeshIntegers — the integers `d, Lk, D, N_c, 15, N_c^d` as mesh readouts, and the retained Hopf-tower route (§3.2; row D6)

Order of attack (Lean before external sources): the mesh paper's Lean project (`YM/mesh/proofs`, a separate package) already proves the readouts;
it is used by the exact statements, not re-derived and not re-searched.

In-house Lean cited (trusted as certified):
* `MeshEPDimensions.spatial_dimension` — `finrank ℝ (meshSpan a) = 3` (the actual AB translations span `ℝ³`);
* `MeshEPDimensions.two_conformal_dimensions` — `finrank ConformalAlgebra 3 = 10`, `ConformalAlgebra 4 = 15`, `so(6) = 15`;
* `MeshEPDimensions.conformal_volume_readout` — `10³ = 1000`;
* `MeshEPDimensions.primitive_linking` — primitive ribbon linking `= 1`;
* `MeshNeighborStates.bond_state_dimension` (`= 11`: twelve actual unit neighbours, one normalisation), `residual_moment_dimension` (`= 7`);
* `MeshNeighborStates.all_mesh_integer_readouts` bundles `3, 1, 11, 7, 10, 15, 15, 1000`.

What this file proves in EP: the readout tuple is exactly the integer tuple of the `m₀` formula; the Hopf-tower route of v1 gives the same tuple;
the arithmetic relations among them (`11 = 12 − 1`, `7 = 11 − 4`, `3 + 1 + 7 = 11`, `conformalDim n = C(n+2, 2)`).

**OPEN (mesh ledger EP-06):** that these readouts are the physical coefficients of the mass law is a model identification (the mesh paper does not
identify the layer-mixing coordinate with a linking number, and `centre_order_not_selected` shows ten is not forced by centre-flux link fields alone).
The two routes agree numerically but differ in meaning: v1 reads `D` as `dim S³ + Lk + dim S⁷`; the mesh reads it as the dimension of normalised
neighbour states (no internal `S⁷` is postulated).

Statements proved: `mesh_tuple_eq_m0_integers`, `volume_is_power`, `bond_from_neighbours`, `residual_from_moments`, `bond_decomposition`,
`conformalDim_eq_choose`, `conformal_readouts_choose`, `hopf_tower_route`, `hopf_tuple_eq_mesh_tuple`, `m0_prefactor_from_readouts`.
-/

namespace YMEP.MeshInt

open YMEP.M0

/-- the readouts of `MeshNeighborStates.all_mesh_integer_readouts` (values as proved there). -/
structure MeshReadouts where
  spatial : ℕ
  linking : ℕ
  bond : ℕ
  residual : ℕ
  conf1 : ℕ
  conf2 : ℕ
  so6 : ℕ
  volume : ℕ
  deriving DecidableEq

def meshReadouts : MeshReadouts := ⟨3, 1, 11, 7, 10, 15, 15, 1000⟩

/-- the integers entering `m0Formula 1 1000 15 M α 11 c`: `(d, Lk, D, N_c, dim, N_c^d)`. -/
def m0Integers : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := (3, 1, 11, 10, 15, 1000)

theorem mesh_tuple_eq_m0_integers :
    (meshReadouts.spatial, meshReadouts.linking, meshReadouts.bond, meshReadouts.conf1, meshReadouts.conf2,
      meshReadouts.volume) = m0Integers := rfl

theorem volume_is_power : meshReadouts.conf1 ^ meshReadouts.spatial = meshReadouts.volume := by decide

theorem bond_from_neighbours : 12 - 1 = meshReadouts.bond := by decide

theorem residual_from_moments : meshReadouts.bond - 4 = meshReadouts.residual := by decide

theorem bond_decomposition :
    meshReadouts.spatial + meshReadouts.linking + meshReadouts.residual = meshReadouts.bond := by decide

/-- `conformalDim n = C(n+2, 2)`, the dimension of `so(n+1, 1)` (and of `so(n+2)`). -/
theorem conformalDim_eq_choose (n : ℕ) : conformalDim n = (n + 2).choose 2 := by
  unfold conformalDim
  rw [Nat.choose_two_right]
  have h : (n + 2) * (n + 2 - 1) = (n + 1) * (n + 2) := by
    rw [show n + 2 - 1 = n + 1 by omega]; ring
  rw [h]

theorem conformal_readouts_choose :
    meshReadouts.conf1 = (3 + 2).choose 2 ∧ meshReadouts.conf2 = (4 + 2).choose 2 ∧
      meshReadouts.so6 = (4 + 2).choose 2 := by decide

/-- the retained v1 (Hopf-tower) route. -/
theorem hopf_tower_route :
    conformalDim 3 = 10 ∧ conformalDim 4 = 15 ∧ 3 + 1 + 7 = 11 ∧ 10 ^ 3 = 1000 := by decide

/-- the two routes give the same integer tuple. -/
theorem hopf_tuple_eq_mesh_tuple :
    (3, 1, 3 + 1 + 7, conformalDim 3, conformalDim 4, 10 ^ 3) = m0Integers := by decide

/-- the `m₀` prefactor `Lk · N_c^d / dim` from the readouts. -/
theorem m0_prefactor_from_readouts :
    ((meshReadouts.linking * meshReadouts.volume : ℕ) : ℚ) / meshReadouts.conf2 = 1000 / 15 := by
  norm_num [meshReadouts]


/-! ### `N_c = 10` from three independent in-house routes (all Lean-certified)

(a) the conformal-algebra readout of the mesh span (`conf1 = 10`, above);
(b) the number of independent real parameters of a symmetric unitary `4 × 4` vertex matrix, the crossing of a link diagram (`PNBridge.crossing_vertex_params`,
    `PNBridge.symUnitaryDim_eq`);
(c) the identity `φ_geom^boson = −(N_c−1)/(N_c+2) = −j(j+1)|_{j=1/2}` holds exactly for `N_c = 10` (`HandTypedAudit.phiBoson_eq_neg_casimir_iff`). -/

theorem Nc_three_routes :
    meshReadouts.conf1 = 10 ∧ YMEP.PNBridge.symUnitaryDim 4 = 10 ∧
    (∀ n : ℝ, n + 2 ≠ 0 → (-(n - 1) / (n + 2) = -((YMEP.Audit.casimir (1 / 2) : ℚ) : ℝ) ↔ n = 10)) :=
  ⟨rfl, YMEP.PNBridge.crossing_vertex_params, fun n hn => YMEP.Audit.phiBoson_eq_neg_casimir_iff n hn⟩

/-- the crossing-vertex count equals the conformal dimension at `d = 3` (route (b) = route (a)). -/
theorem crossing_eq_conformal : YMEP.PNBridge.symUnitaryDim (3 + 1) = (conformalDim 3 : ℚ) :=
  YMEP.PNBridge.Nc_from_crossing.2


/-! ### Fourth reading: the coordination number `z = 12` (mesh Lean `EPStrand.mesh_integers`, trusted)
 -/

def coordination : ℕ := 6 + 3 + 3

theorem coordination_readouts :
    coordination - 2 = meshReadouts.conf1 ∧ coordination - 1 = meshReadouts.bond ∧ Nat.choose 6 2 = meshReadouts.conf2 := by
  decide

/-- the Kauffman level of §4.1: `r = k + 2 = z`. -/
theorem kauffman_level_is_coordination : (meshReadouts.conf1 + 2) = coordination := by decide

end YMEP.MeshInt
