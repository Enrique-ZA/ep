import proofs.mesh_winding
import proofs.mesh_dimensionless_invariants

/-!
# The actual mesh's basal hexagon as a topological cycle

https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/GaugeRescale.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Complex/Circle.html

All polygon coordinates are the basal coordinates of `MeshABShell.site`.
The planar body is specified by three pairs of linear inequalities; the
six-edge boundary identification is a proof obligation, not a definition
equating an arbitrary loop with a circle.
-/

open Set Metric
open scoped Topology

namespace MeshHexWinding

noncomputable def qCoord : ℂ →L[ℝ] ℝ :=
  Complex.reCLM - (1 / Real.sqrt 3) • Complex.imCLM

noncomputable def rCoord : ℂ →L[ℝ] ℝ :=
  (2 / Real.sqrt 3) • Complex.imCLM

noncomputable def point (q r : ℝ) : ℂ :=
  (q + r/2 : ℝ) + (r * Real.sqrt 3 / 2 : ℝ) * Complex.I

theorem point_coords (q r : ℝ) : qCoord (point q r) = q ∧ rCoord (point q r) = r := by
  have hs : Real.sqrt (3:ℝ) ≠ 0 := by positivity
  constructor <;> simp [qCoord, rCoord, point, div_eq_mul_inv] <;>
    field_simp [hs] <;> ring

theorem point_reconstruct (z : ℂ) : point (qCoord z) (rCoord z) = z := by
  have hs : Real.sqrt (3:ℝ) ≠ 0 := by positivity
  apply Complex.ext <;> simp [point, qCoord, rCoord, div_eq_mul_inv] <;>
    field_simp [hs] <;> ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

theorem coords_ext {z w : ℂ} (hq : qCoord z = qCoord w) (hr : rCoord z = rCoord w) : z = w := by
  rw [← point_reconstruct z, ← point_reconstruct w, hq, hr]

/-- The planar hexagon in the mesh's own basal coordinates. -/
noncomputable def body : Set ℂ :=
  qCoord ⁻¹' Icc (-1) 1 ∩ (rCoord ⁻¹' Icc (-1) 1 ∩
    (qCoord + rCoord) ⁻¹' Icc (-1) 1)

theorem mem_body (z : ℂ) : z ∈ body ↔
    |qCoord z| ≤ 1 ∧ |rCoord z| ≤ 1 ∧ |qCoord z + rCoord z| ≤ 1 := by
  simp [body, abs_le, and_assoc]

theorem body_convex : Convex ℝ body :=
  ((convex_Icc (-1:ℝ) 1).linear_preimage qCoord.toLinearMap).inter
    (((convex_Icc (-1:ℝ) 1).linear_preimage rCoord.toLinearMap).inter
      ((convex_Icc (-1:ℝ) 1).linear_preimage (qCoord + rCoord).toLinearMap))

theorem body_closed : IsClosed body :=
  (isClosed_Icc.preimage qCoord.continuous).inter
    ((isClosed_Icc.preimage rCoord.continuous).inter
      (isClosed_Icc.preimage (qCoord + rCoord).continuous))

theorem strict_mem_interior (z : ℂ)
    (hq : |qCoord z| < 1) (hr : |rCoord z| < 1) (hs : |qCoord z + rCoord z| < 1) :
    z ∈ interior body := by
  let U : Set ℂ := {w | |qCoord w| < 1 ∧ |rCoord w| < 1 ∧ |qCoord w + rCoord w| < 1}
  have hopen : IsOpen U :=
    (isOpen_lt qCoord.continuous.abs continuous_const).inter
      ((isOpen_lt rCoord.continuous.abs continuous_const).inter
        (isOpen_lt (qCoord.continuous.add rCoord.continuous).abs continuous_const))
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨hq,hr,hs⟩)
    (fun w hw => (mem_body w).mpr ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩)

theorem body_interior_nonempty : (interior body).Nonempty :=
  ⟨0, strict_mem_interior 0 (by simp) (by simp) (by simp)⟩

theorem body_bounded : Bornology.IsBounded body := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨4, fun z hz => ?_⟩
  obtain ⟨hq,hr,hs⟩ := (mem_body z).mp hz
  have him : |z.im| ≤ Real.sqrt 3 / 2 := by
    have hre : z.im = rCoord z * Real.sqrt 3 / 2 := by
      have := congrArg Complex.im (point_reconstruct z)
      simpa [point] using this.symm
    rw [hre, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    norm_num
    simpa only [one_mul] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg 3)) (by norm_num : (0:ℝ) ≤ 2)
  have hrem : |z.re| ≤ 3/2 := by
    have hre : z.re = qCoord z + rCoord z / 2 := by
      have := congrArg Complex.re (point_reconstruct z)
      simpa [point] using this.symm
    rw [hre]
    calc |qCoord z + rCoord z / 2| ≤ |qCoord z| + |rCoord z / 2| := abs_add_le _ _
      _ ≤ 3/2 := by rw [abs_div]; norm_num; linarith
  have hroot : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 4 := by linarith

def vertexIndex (i : Fin 6) : ℤ × ℤ :=
  ![(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)] i

noncomputable def vertex (i : Fin 6) : ℂ :=
  point (vertexIndex i).1 (vertexIndex i).2

theorem vertices_are_seed : Finset.univ.image vertexIndex = ScorecardMesh.basalSix := by
  decide +kernel

/-- The complex plane is the actual AB layer k=0, not a second mesh. -/
noncomputable def toMeshPlane (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.re, z.im, 0]

theorem vertex_is_actual_site (i : Fin 6) :
    toMeshPlane (vertex i) =
      MeshABShell.site (vertexIndex i).1 (vertexIndex i).2 0 := by
  ext j
  fin_cases j <;> simp [toMeshPlane, vertex, point, MeshABShell.site] <;> ring

@[simp] theorem qCoord_point (q r : ℝ) : qCoord (point q r) = q := (point_coords q r).1
@[simp] theorem rCoord_point (q r : ℝ) : rCoord (point q r) = r := (point_coords q r).2

theorem mem_interior_body (z : ℂ) : z ∈ interior body ↔
    |qCoord z| < 1 ∧ |rCoord z| < 1 ∧ |qCoord z + rCoord z| < 1 := by
  constructor
  · intro hz
    have test (f : ℂ →L[ℝ] ℝ) (hf : Function.Surjective f)
        (hsub : body ⊆ f ⁻¹' Icc (-1) 1) : |f z| < 1 := by
      have hi := interior_mono hsub hz
      rw [f.interior_preimage hf, interior_Icc] at hi
      exact abs_lt.mpr hi
    refine ⟨test qCoord (fun x => ⟨point x 0, by simp⟩) (fun _ h => h.1),
      test rCoord (fun x => ⟨point 0 x, by simp⟩) (fun _ h => h.2.1), ?_⟩
    exact test (qCoord + rCoord) (fun x => ⟨point x 0, by simp⟩) (fun _ h => h.2.2)
  · rintro ⟨hq,hr,hs⟩
    exact strict_mem_interior z hq hr hs

theorem mem_frontier_body (z : ℂ) : z ∈ frontier body ↔
    (|qCoord z| ≤ 1 ∧ |rCoord z| ≤ 1 ∧ |qCoord z + rCoord z| ≤ 1) ∧
    (|qCoord z| = 1 ∨ |rCoord z| = 1 ∨ |qCoord z + rCoord z| = 1) := by
  rw [frontier, body_closed.closure_eq]
  simp only [mem_sdiff, mem_body, mem_interior_body]
  constructor
  · rintro ⟨hm, hn⟩
    refine ⟨hm, ?_⟩
    by_contra h
    simp only [not_or] at h
    exact hn ⟨lt_iff_le_and_ne.mpr ⟨hm.1,h.1⟩,
      lt_iff_le_and_ne.mpr ⟨hm.2.1,h.2.1⟩,
      lt_iff_le_and_ne.mpr ⟨hm.2.2,h.2.2⟩⟩
  · rintro ⟨hm, he⟩
    refine ⟨hm, ?_⟩
    rintro ⟨hq,hr,hs⟩
    rcases he with h | h | h <;> linarith

noncomputable def edgePoint (i : Fin 6) (t : ℝ) : ℂ :=
  (1-t) • vertex i + t • vertex (i+1)

/-- Union of the actual straight edges, independently of the convex body. -/
noncomputable def edges : Set ℂ :=
  {z | ∃ (i : Fin 6) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ z = edgePoint i t}

theorem edgePoint_coords (i : Fin 6) (t : ℝ) :
    qCoord (edgePoint i t) = (1-t)*(vertexIndex i).1 + t*(vertexIndex (i+1)).1 ∧
    rCoord (edgePoint i t) = (1-t)*(vertexIndex i).2 + t*(vertexIndex (i+1)).2 := by
  constructor <;>
    simp only [edgePoint, map_add, map_smul, vertex, qCoord_point, rCoord_point, smul_eq_mul]

theorem edges_subset_frontier : edges ⊆ frontier body := by
  rintro z ⟨i,t,ht0,ht1,rfl⟩
  rw [mem_frontier_body, (edgePoint_coords i t).1, (edgePoint_coords i t).2]
  fin_cases i <;> norm_num [vertexIndex, abs_le] <;> grind

theorem frontier_subset_edges : frontier body ⊆ edges := by
  intro z hz
  obtain ⟨hm,hb⟩ := (mem_frontier_body z).mp hz
  obtain ⟨hq0,hq1⟩ := abs_le.mp hm.1
  obtain ⟨hr0,hr1⟩ := abs_le.mp hm.2.1
  obtain ⟨hs0,hs1⟩ := abs_le.mp hm.2.2
  simp only [abs_eq (show (0:ℝ) ≤ 1 by norm_num)] at hb
  rcases hb with (h|h) | (h|h) | (h|h)
  · refine ⟨5, rCoord z + 1, by linarith, by linarith, ?_⟩
    apply coords_ext <;> first | rw [(edgePoint_coords _ _).1] | rw [(edgePoint_coords _ _).2]
    all_goals norm_num [vertexIndex] <;> linarith
  · refine ⟨2, 1-rCoord z, by linarith, by linarith, ?_⟩
    apply coords_ext <;> first | rw [(edgePoint_coords _ _).1] | rw [(edgePoint_coords _ _).2]
    all_goals norm_num [vertexIndex] <;> linarith
  · refine ⟨1, -qCoord z, by linarith, by linarith, ?_⟩
    apply coords_ext <;> first | rw [(edgePoint_coords _ _).1] | rw [(edgePoint_coords _ _).2]
    all_goals norm_num [vertexIndex] <;> linarith
  · refine ⟨4, qCoord z, by linarith, by linarith, ?_⟩
    apply coords_ext <;> first | rw [(edgePoint_coords _ _).1] | rw [(edgePoint_coords _ _).2]
    all_goals norm_num [vertexIndex] <;> linarith
  · refine ⟨0, rCoord z, by linarith, by linarith, ?_⟩
    apply coords_ext <;> first | rw [(edgePoint_coords _ _).1] | rw [(edgePoint_coords _ _).2]
    all_goals norm_num [vertexIndex] <;> linarith
  · refine ⟨3, -rCoord z, by linarith, by linarith, ?_⟩
    apply coords_ext <;> first | rw [(edgePoint_coords _ _).1] | rw [(edgePoint_coords _ _).2]
    all_goals norm_num [vertexIndex] <;> linarith

theorem frontier_eq_edges : frontier body = edges :=
  Subset.antisymm frontier_subset_edges edges_subset_frontier

theorem point_sub (q r u v : ℝ) : point q r - point u v = point (q-u) (r-v) := by
  apply Complex.ext <;> simp [point] <;> ring

theorem point_norm_sq (q r : ℝ) : ‖point q r‖^2 = q^2 + q*r + r^2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, point]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem edge_length (i : Fin 6) : ‖vertex (i+1) - vertex i‖ = 1 := by
  have hsq : ‖vertex (i+1) - vertex i‖^2 = 1 := by
    simp only [vertex, point_sub, point_norm_sq]
    fin_cases i <;> norm_num [vertexIndex]
  nlinarith [norm_nonneg (vertex (i+1) - vertex i)]

/-- Apply the retrieved convex-body theorem only after checking its hypotheses. -/
noncomputable def ambientHomeomorph : ℂ ≃ₜ ℂ :=
  Classical.choose (exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    body_convex body_interior_nonempty body_bounded)

theorem ambient_image_edges : ambientHomeomorph '' edges = sphere 0 1 := by
  rw [← frontier_eq_edges]
  exact (Classical.choose_spec (exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    body_convex body_interior_nonempty body_bounded)).2.2

noncomputable def perimeterCircle : edges ≃ₜ Circle :=
  (ambientHomeomorph.image edges).trans (Homeomorph.setCongr ambient_image_edges)

/-- A phase coordinate on the actual six-edge perimeter. Its orientation is
fixed once this homeomorphism is chosen. -/
noncomputable def phaseHomeomorph : AddCircle (1:ℝ) ≃ₜ edges :=
  (AddCircle.homeomorphCircle one_ne_zero).trans perimeterCircle.symm

noncomputable def phaseCover : ℝ → edges :=
  phaseHomeomorph ∘ ((↑) : ℝ → AddCircle (1:ℝ))

theorem phaseCover_isCover :
    IsAddQuotientCoveringMap phaseCover (AddSubgroup.zmultiples (1:ℝ)) :=
  (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).homeomorph_comp phaseHomeomorph

noncomputable def base : edges := phaseCover 0

/-- Integer winding is derived for loops on the mesh perimeter itself. -/
noncomputable def windingIso : FundamentalGroup edges base ≃* Multiplicative ℤ :=
  (phaseCover_isCover.fundamentalGroupEquiv ⟨0,rfl⟩).trans
    (MulOpposite.opMulEquiv.symm.trans
      (MeshWinding.multiplesEquiv (1:ℝ) one_ne_zero).symm.toMultiplicative)

noncomputable def windingNumber (γ : FundamentalGroup edges base) : ℤ :=
  (windingIso γ).toAdd

theorem windingNumber_mul (γ δ : FundamentalGroup edges base) :
    windingNumber (γ*δ) = windingNumber γ + windingNumber δ :=
  congrArg Multiplicative.toAdd (windingIso.map_mul γ δ)

theorem windingNumber_inv (γ : FundamentalGroup edges base) :
    windingNumber γ⁻¹ = -windingNumber γ := by
  simp [windingNumber, map_inv]

theorem windingNumber_homotopic (γ δ : Path base base) (h : γ.Homotopic δ) :
    windingNumber (FundamentalGroup.fromPath (.mk γ)) = windingNumber (FundamentalGroup.fromPath (.mk δ)) :=
  congrArg (fun q => windingNumber (FundamentalGroup.fromPath q)) (Path.Homotopic.Quotient.eq.mpr h)

open unitInterval in
theorem windingNumber_from_lift (γ : Path base base) (f : C(I,ℝ))
    (hf : phaseCover ∘ f = γ) (hzero : f 0 = 0) (n : ℤ) (hend : f 1 = n • (1:ℝ)) :
    windingNumber (FundamentalGroup.fromPath (.mk γ)) = n := by
  let cov := phaseCover_isCover
  have hflift : f = cov.isCoveringMap.liftPath γ 0 (by exact γ.source) :=
    (cov.isCoveringMap.eq_liftPath_iff' _).mpr ⟨hf,hzero⟩
  have hdeck : cov.fundamentalGroupToMulOpposite ⟨0,rfl⟩ (FundamentalGroup.fromPath (.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd (MeshWinding.multiples (1:ℝ) n)) := by
    apply cov.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    change n • (1:ℝ) + 0 = cov.isCoveringMap.liftPath γ 0 _ 1
    rw [← hflift, hend, add_zero]
  have hresult : windingIso (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd n := by
    change Multiplicative.ofAdd
      ((MeshWinding.multiplesEquiv (1:ℝ) one_ne_zero).symm
        (cov.fundamentalGroupToMulOpposite ⟨0,rfl⟩ (FundamentalGroup.fromPath (.mk γ))).unop.toAdd) = _
    rw [hdeck]
    exact congrArg Multiplicative.ofAdd
      ((MeshWinding.multiplesEquiv (1:ℝ) one_ne_zero).symm_apply_apply n)
  exact congrArg Multiplicative.toAdd hresult

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- An actual closed perimeter strand for every signed integer winding. -/
noncomputable def turnLoop (n : ℤ) : Path base base :=
  (MeshWinding.turnLoop (1:ℝ) n).map phaseHomeomorph.continuous

open unitInterval in
theorem windingNumber_turnLoop (n : ℤ) : windingNumber (FundamentalGroup.fromPath (.mk (turnLoop n))) = n := by
  apply windingNumber_from_lift (turnLoop n)
    ⟨fun t => n • ((t:ℝ)*(1:ℝ)), by fun_prop⟩ rfl
  · simp
  · simp

theorem all_integer_windings (n : ℤ) :
    ∃ γ : Path base base, windingNumber (FundamentalGroup.fromPath (.mk γ)) = n :=
  ⟨turnLoop n, windingNumber_turnLoop n⟩

theorem toMeshPlane_add (z w : ℂ) :
    toMeshPlane (z+w) = toMeshPlane z + toMeshPlane w := by
  ext i
  fin_cases i <;> simp [toMeshPlane]

theorem toMeshPlane_sub (z w : ℂ) :
    toMeshPlane (z-w) = toMeshPlane z - toMeshPlane w := by
  ext i
  fin_cases i <;> simp [toMeshPlane]

theorem toMeshPlane_real_mul (a : ℝ) (z : ℂ) :
    toMeshPlane ((a:ℂ)*z) = a • toMeshPlane z := by
  ext i
  fin_cases i <;> simp [toMeshPlane]

theorem toMeshPlane_smul (a : ℝ) (z : ℂ) :
    toMeshPlane (a • z) = a • toMeshPlane z := by
  ext i
  fin_cases i <;> simp [toMeshPlane]

theorem toMeshPlane_norm (z : ℂ) : ‖toMeshPlane z‖ = ‖z‖ := by
  have hs : ‖toMeshPlane z‖^2 = ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Complex.sq_norm]
    simp [toMeshPlane, Fin.sum_univ_succ, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (toMeshPlane z), norm_nonneg z]

theorem toMeshPlane_isometry : Isometry toMeshPlane := by
  apply isometry_iff_dist_eq.mpr
  intro z w
  rw [dist_eq_norm, dist_eq_norm, ← toMeshPlane_sub, toMeshPlane_norm]

theorem actual_edge_length (i : Fin 6) :
    ‖MeshABShell.site (vertexIndex (i+1)).1 (vertexIndex (i+1)).2 0 -
      MeshABShell.site (vertexIndex i).1 (vertexIndex i).2 0‖ = 1 := by
  rw [← vertex_is_actual_site, ← vertex_is_actual_site, ← toMeshPlane_sub,
    toMeshPlane_norm, edge_length]

noncomputable def scaledEdges (a : ℝ) : Set ℂ :=
  (fun z : ℂ => (a:ℂ)*z) '' edges

noncomputable def scaleHomeomorph (a : ℝ) (ha : 0 < a) : edges ≃ₜ scaledEdges a :=
  (Homeomorph.mulLeft₀ (a:ℂ) (by exact_mod_cast ha.ne')).image edges

noncomputable def planeImage (s : Set ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  range (fun z : s => toMeshPlane z)

noncomputable def planeImageHomeomorph (s : Set ℂ) : s ≃ₜ planeImage s :=
  (toMeshPlane_isometry.comp (isometry_subtype_coe : Isometry ((↑) : s → ℂ))).isometryEquivOnRange.toHomeomorph

/-- The actual three-dimensional closed cycle at positive physical edge length a. -/
noncomputable def actualCycle (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  planeImage (scaledEdges a)

noncomputable def actualPhase (a : ℝ) (ha : 0 < a) :
    AddCircle (1:ℝ) ≃ₜ actualCycle a :=
  (phaseHomeomorph.trans (scaleHomeomorph a ha)).trans
    (planeImageHomeomorph (scaledEdges a))

theorem edgePoint_actual (a : ℝ) (i : Fin 6) (t : ℝ) :
    toMeshPlane ((a:ℂ)*edgePoint i t) =
      (1-t) • (a • MeshABShell.site (vertexIndex i).1 (vertexIndex i).2 0) +
      t • (a • MeshABShell.site (vertexIndex (i+1)).1 (vertexIndex (i+1)).2 0) := by
  rw [toMeshPlane_real_mul, edgePoint, toMeshPlane_add]
  simp only [toMeshPlane_smul, vertex_is_actual_site, smul_add, smul_smul]
  simp only [mul_comm]

/-- Every point of the cycle, and only such points, lies on an actual basal
unit-edge segment, scaled by the same physical edge length. -/
theorem mem_actualCycle (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ actualCycle a ↔ ∃ (i : Fin 6) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      p = (1-t) • (a • MeshABShell.site (vertexIndex i).1 (vertexIndex i).2 0) +
        t • (a • MeshABShell.site (vertexIndex (i+1)).1 (vertexIndex (i+1)).2 0) := by
  constructor
  · rintro ⟨⟨w,hw⟩,hp⟩
    obtain ⟨z,hz,hw⟩ := hw
    obtain ⟨i,t,h0,h1,hz⟩ := hz
    change toMeshPlane w = p at hp
    refine ⟨i,t,h0,h1,?_⟩
    rw [← hp, ← hw, hz, edgePoint_actual]
  · rintro ⟨i,t,h0,h1,hp⟩
    refine ⟨⟨(a:ℂ)*edgePoint i t, ⟨edgePoint i t,⟨i,t,h0,h1,rfl⟩,rfl⟩⟩,?_⟩
    exact (edgePoint_actual a i t).trans hp.symm

theorem scaled_vertex_site (a : ℝ) (i : Fin 6) :
    toMeshPlane ((a:ℂ)*vertex i) =
      a • MeshABShell.site (vertexIndex i).1 (vertexIndex i).2 0 := by
  rw [toMeshPlane_real_mul, vertex_is_actual_site]

theorem scaled_edge_length (a : ℝ) (ha : 0 < a) (i : Fin 6) :
    ‖a • MeshABShell.site (vertexIndex (i+1)).1 (vertexIndex (i+1)).2 0 -
      a • MeshABShell.site (vertexIndex i).1 (vertexIndex i).2 0‖ = a := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, actual_edge_length, mul_one]

section Transport
variable {X : Type*} [TopologicalSpace X] (e : AddCircle (1:ℝ) ≃ₜ X)

/-- The same checked deck-group construction after a geometric homeomorphism. -/
noncomputable def transportedWindingIso : FundamentalGroup X (e 0) ≃* Multiplicative ℤ :=
  (((AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).homeomorph_comp e).fundamentalGroupEquiv
    ⟨0,rfl⟩).trans (MulOpposite.opMulEquiv.symm.trans
      (MeshWinding.multiplesEquiv (1:ℝ) one_ne_zero).symm.toMultiplicative)

noncomputable def transportedWinding (γ : FundamentalGroup X (e 0)) : ℤ :=
  (transportedWindingIso e γ).toAdd

theorem transportedWinding_mul (γ δ : FundamentalGroup X (e 0)) :
    transportedWinding e (γ*δ) = transportedWinding e γ + transportedWinding e δ :=
  congrArg Multiplicative.toAdd ((transportedWindingIso e).map_mul γ δ)

theorem transportedWinding_inv (γ : FundamentalGroup X (e 0)) :
    transportedWinding e γ⁻¹ = -transportedWinding e γ := by
  simp [transportedWinding, map_inv]

theorem transportedWinding_homotopic (γ δ : Path (e 0) (e 0)) (h : γ.Homotopic δ) :
    transportedWinding e (FundamentalGroup.fromPath (.mk γ)) = transportedWinding e (FundamentalGroup.fromPath (.mk δ)) :=
  congrArg (fun q => transportedWinding e (FundamentalGroup.fromPath q)) (Path.Homotopic.Quotient.eq.mpr h)

open unitInterval in
theorem transportedWinding_from_lift (γ : Path (e 0) (e 0)) (f : C(I,ℝ))
    (hf : (fun x : ℝ => e (x : AddCircle (1:ℝ))) ∘ f = γ)
    (hzero : f 0 = 0) (n : ℤ) (hend : f 1 = n • (1:ℝ)) :
    transportedWinding e (FundamentalGroup.fromPath (.mk γ)) = n := by
  let cov := (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).homeomorph_comp e
  have hflift : f = cov.isCoveringMap.liftPath γ 0 (by exact γ.source) :=
    (cov.isCoveringMap.eq_liftPath_iff' _).mpr ⟨hf,hzero⟩
  have hdeck : cov.fundamentalGroupToMulOpposite ⟨0,rfl⟩ (FundamentalGroup.fromPath (.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd (MeshWinding.multiples (1:ℝ) n)) := by
    apply cov.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    change n • (1:ℝ) + 0 = cov.isCoveringMap.liftPath γ 0 _ 1
    rw [← hflift, hend, add_zero]
  have hresult : transportedWindingIso e (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd n := by
    change Multiplicative.ofAdd
      ((MeshWinding.multiplesEquiv (1:ℝ) one_ne_zero).symm
        (cov.fundamentalGroupToMulOpposite ⟨0,rfl⟩ (FundamentalGroup.fromPath (.mk γ))).unop.toAdd) = _
    rw [hdeck]
    exact congrArg Multiplicative.ofAdd
      ((MeshWinding.multiplesEquiv (1:ℝ) one_ne_zero).symm_apply_apply n)
  exact congrArg Multiplicative.toAdd hresult

noncomputable def transportedTurnLoop (n : ℤ) : Path (e 0) (e 0) :=
  (MeshWinding.turnLoop (1:ℝ) n).map e.continuous

open unitInterval in
theorem transportedTurnLoop_winding (n : ℤ) :
    transportedWinding e (FundamentalGroup.fromPath (.mk (transportedTurnLoop e n))) = n := by
  apply transportedWinding_from_lift e (transportedTurnLoop e n)
    ⟨fun t => n • ((t:ℝ)*(1:ℝ)), by fun_prop⟩ rfl
  · simp
  · simp
end Transport

/-- Scale-independent integer winding on actual mesh edges in Euclidean 3-space. -/
theorem actual_all_integer_windings (a : ℝ) (ha : 0 < a) (n : ℤ) :
    ∃ γ : Path (actualPhase a ha 0) (actualPhase a ha 0),
      transportedWinding (actualPhase a ha) (FundamentalGroup.fromPath (.mk γ)) = n :=
  ⟨transportedTurnLoop (actualPhase a ha) n, transportedTurnLoop_winding _ n⟩

theorem actual_winding_scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    transportedWinding (actualPhase a ha)
        (FundamentalGroup.fromPath (.mk (transportedTurnLoop (actualPhase a ha) n))) =
      transportedWinding (actualPhase b hb)
        (FundamentalGroup.fromPath (.mk (transportedTurnLoop (actualPhase b hb) n))) := by
  rw [transportedTurnLoop_winding, transportedTurnLoop_winding]

/-- The convergence and winding readouts use the same scaled AB site family. -/
theorem mesh_dimensionless_with_winding (a : ℝ) (ha : 0 < a) :
    ((∀ q r : ℤ, ‖a • MeshABShell.site q r 0‖^2/a^2 = 1 ↔
        (q,r) ∈ ScorecardMesh.basalSix) ∧
      (∀ m n : ℕ, MeshDimensionless.walks a m n = m^n) ∧
      (∀ R : ℕ, MeshABShell.scaledShell a R = MeshABShell.shell R) ∧
      Filter.Tendsto
        (fun n => (MeshDimensionless.walks a (n+1) n : ℝ) /
          (MeshDimensionless.walks a n n : ℝ)) Filter.atTop (𝓝 (Real.exp 1)) ∧
      Filter.Tendsto
        (fun R : ℕ => Real.log (1/((MeshABShell.scaledShell a R).card:ℝ)) /
          Real.log (R:ℝ)) Filter.atTop (𝓝 (-2))) ∧
    (∀ n : ℤ, ∃ γ : Path (actualPhase a ha 0) (actualPhase a ha 0),
      transportedWinding (actualPhase a ha) (FundamentalGroup.fromPath (.mk γ)) = n) :=
  ⟨MeshDimensionless.mesh_dimensionless_convergence a ha, actual_all_integer_windings a ha⟩

end MeshHexWinding

#print axioms MeshHexWinding.point_coords
#print axioms MeshHexWinding.body_convex
#print axioms MeshHexWinding.body_bounded
#print axioms MeshHexWinding.body_interior_nonempty
#print axioms MeshHexWinding.vertex_is_actual_site
#print axioms MeshHexWinding.frontier_eq_edges
#print axioms MeshHexWinding.edge_length
#print axioms MeshHexWinding.windingIso
#print axioms MeshHexWinding.windingNumber_mul
#print axioms MeshHexWinding.windingNumber_inv
#print axioms MeshHexWinding.windingNumber_homotopic
#print axioms MeshHexWinding.windingNumber_turnLoop
#print axioms MeshHexWinding.all_integer_windings
#print axioms MeshHexWinding.toMeshPlane_isometry
#print axioms MeshHexWinding.actualPhase
#print axioms MeshHexWinding.scaled_edge_length
#print axioms MeshHexWinding.actual_all_integer_windings
#print axioms MeshHexWinding.actual_winding_scale
#print axioms MeshHexWinding.mem_actualCycle
#print axioms MeshHexWinding.transportedWinding_homotopic
#print axioms MeshHexWinding.mesh_dimensionless_with_winding
