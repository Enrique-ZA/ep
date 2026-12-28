import proofs.mesh_hex_winding

/-!
# Actual basal edges with a closed unit-normal framing

https://arxiv.org/pdf/math-ph/0503012 (ribbon twist and Gauss writhe integrals)
https://onlinelibrary.wiley.com/doi/abs/10.1002/1097-0282%2820001015%2954%3A5%3C307%3A%3AAID-BIP20%3E3.0.CO%3B2-Y
(polygonal-chain writhe)
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/Deriv/Prod.html

The normal field makes n turns on one edge and is vertical on the other
edges. It agrees at every vertex. We compute the edgewise twist integral
and the planar polygon's Gauss-writhe integral from their integrands.
This is not an assumed general linking-number identity or a stability rule.
-/

open scoped BigOperators Matrix

namespace MeshFramedCycle

abbrev Vec := Fin 3 → ℝ

noncomputable def vertex (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  MeshABShell.site (MeshHexWinding.vertexIndex i).1 (MeshHexWinding.vertexIndex i).2 0

noncomputable def tangent (i : Fin 6) : Vec :=
  fun j => vertex (i+1) j - vertex i j

theorem tangent_planar (i : Fin 6) : tangent i 2 = 0 := by
  simp [tangent, vertex, MeshABShell.site]

theorem tangent_unit (i : Fin 6) : dotProduct (tangent i) (tangent i) = 1 := by
  have hs := MeshHexWinding.actual_edge_length i
  have hs2 : ‖vertex (i+1) - vertex i‖^2 = 1 := by
    simpa only [vertex, hs, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq] at hs2
  simpa [tangent, dotProduct, pow_two] using hs2

theorem tangent_xy (i : Fin 6) : (tangent i 0)^2 + (tangent i 1)^2 = 1 := by
  have h := tangent_unit i
  simpa [dotProduct, Fin.sum_univ_succ, tangent_planar, pow_two] using h

/-- The unit tangent is independent of a positive change of length units. -/
theorem scaled_unit_tangent (a : ℝ) (ha : 0 < a) (i : Fin 6) (j : Fin 3) :
    ((a • vertex (i+1) - a • vertex i) j) /
      ‖a • vertex (i+1) - a • vertex i‖ = tangent i j := by
  rw [show ‖a • vertex (i+1) - a • vertex i‖ = a from
    MeshHexWinding.scaled_edge_length a ha i]
  simp [tangent, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp

def vertical : Vec := ![0,0,1]

noncomputable def rate (i : Fin 6) (n : ℤ) : ℝ :=
  if i = 0 then 2*Real.pi*(n:ℝ) else 0

noncomputable def normalField (i : Fin 6) (n : ℤ) (t : ℝ) : Vec :=
  ![tangent i 1 * Real.sin (rate i n*t),
    -(tangent i 0) * Real.sin (rate i n*t),
    Real.cos (rate i n*t)]

noncomputable def normalDerivative (i : Fin 6) (n : ℤ) (t : ℝ) : Vec :=
  ![tangent i 1 * (Real.cos (rate i n*t)*rate i n),
    -(tangent i 0) * (Real.cos (rate i n*t)*rate i n),
    -Real.sin (rate i n*t)*rate i n]

theorem normal_hasDerivAt (i : Fin 6) (n : ℤ) (t : ℝ) :
    HasDerivAt (normalField i n) (normalDerivative i n t) t := by
  have hangle : HasDerivAt (fun s : ℝ => rate i n*s) (rate i n) t := by
    simpa using (hasDerivAt_id t).const_mul (rate i n)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [normalField, normalDerivative] using hangle.sin.const_mul (tangent i 1)
  · simpa [normalField, normalDerivative] using hangle.sin.const_mul (-(tangent i 0))
  · simpa [normalField, normalDerivative] using hangle.cos

theorem normal_unit (i : Fin 6) (n : ℤ) (t : ℝ) :
    dotProduct (normalField i n t) (normalField i n t) = 1 := by
  have he : dotProduct (normalField i n t) (normalField i n t) =
      ((tangent i 0)^2 + (tangent i 1)^2) * (Real.sin (rate i n*t))^2 +
        (Real.cos (rate i n*t))^2 := by
    simp [normalField, dotProduct, Fin.sum_univ_succ]
    ring
  rw [he, tangent_xy, one_mul, Real.sin_sq_add_cos_sq]

theorem normal_perpendicular (i : Fin 6) (n : ℤ) (t : ℝ) :
    dotProduct (tangent i) (normalField i n t) = 0 := by
  simp [normalField, dotProduct, Fin.sum_univ_succ, tangent_planar]
  ring

theorem normal_at_zero (i : Fin 6) (n : ℤ) : normalField i n 0 = vertical := by
  simp [normalField, vertical]

theorem normal_at_one (i : Fin 6) (n : ℤ) : normalField i n 1 = vertical := by
  have hs : Real.sin (2*Real.pi*(n:ℝ)) = 0 := by
    simpa [mul_comm] using Real.sin_add_int_mul_two_pi 0 n
  have hc : Real.cos (2*Real.pi*(n:ℝ)) = 1 := by
    simpa [mul_comm] using Real.cos_int_mul_two_pi n
  by_cases hi : i = 0 <;> simp [normalField, vertical, rate, hi, hs, hc]

theorem normal_glues (i : Fin 6) (n : ℤ) :
    normalField i n 1 = normalField (i+1) n 0 := by
  rw [normal_at_one, normal_at_zero]

noncomputable def twistDensity (i : Fin 6) (n : ℤ) (t : ℝ) : ℝ :=
  dotProduct (crossProduct (tangent i) (normalField i n t)) (deriv (normalField i n) t)

theorem twistDensity_eq_rate (i : Fin 6) (n : ℤ) (t : ℝ) :
    twistDensity i n t = rate i n := by
  rw [twistDensity, (normal_hasDerivAt i n t).deriv]
  have he : dotProduct (crossProduct (tangent i) (normalField i n t))
      (normalDerivative i n t) =
      rate i n * ((tangent i 0)^2 + (tangent i 1)^2) *
        ((Real.sin (rate i n*t))^2 + (Real.cos (rate i n*t))^2) := by
    simp only [normalField, normalDerivative, cross_apply, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    simp only [tangent_planar]
    ring
  rw [he, tangent_xy, Real.sin_sq_add_cos_sq]
  ring

/-- Edgewise ribbon twist, with the actual normal derivative. -/
noncomputable def twist (n : ℤ) : ℝ :=
  (∑ i : Fin 6, ∫ t in (0:ℝ)..1, twistDensity i n t) / (2*Real.pi)

theorem twist_eq (n : ℤ) : twist n = (n:ℝ) := by
  simp only [twist, twistDensity_eq_rate, intervalIntegral.integral_const,
    sub_zero, one_smul]
  simp [rate]

/-- A point on an actual scaled mesh-edge segment. -/
noncomputable def edge (a : ℝ) (i : Fin 6) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • vertex i + t • (a • vertex (i+1) - a • vertex i)

theorem edge_planar (a : ℝ) (i : Fin 6) (t : ℝ) : edge a i t 2 = 0 := by
  simp [edge, vertex, MeshABShell.site]

noncomputable def edgeVelocity (a : ℝ) (i : Fin 6) : Vec := a • tangent i

theorem edge_hasDerivAt (a : ℝ) (i : Fin 6) (t : ℝ) :
    HasDerivAt (fun s j => edge a i s j) (edgeVelocity a i) t := by
  apply hasDerivAt_pi.mpr
  intro j
  simp only [edge, edgeVelocity, tangent, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [mul_sub] using
    (hasDerivAt_mul_const (x := t) (a * vertex (i+1) j - a * vertex i j)).const_add
      (a * vertex i j)

theorem edge_eq_actual (a : ℝ) (i : Fin 6) (t : ℝ) :
    edge a i t = MeshHexWinding.toMeshPlane ((a:ℂ)*MeshHexWinding.edgePoint i t) := by
  rw [MeshHexWinding.edgePoint_actual]
  simp only [edge, vertex, smul_add, smul_sub, smul_smul]
  module

theorem planar_triple_zero (u v w : Vec) (hu : u 2 = 0) (hv : v 2 = 0) (hw : w 2 = 0) :
    dotProduct (crossProduct u v) w = 0 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_succ, hu, hv, hw]

noncomputable def writheDensity (a : ℝ) (i j : Fin 6) (s t : ℝ) : ℝ :=
  dotProduct (crossProduct (edgeVelocity a i) (edgeVelocity a j))
      (fun k => (edge a i s - edge a j t) k) /
    ‖edge a i s - edge a j t‖^3

theorem writheDensity_zero (a : ℝ) (i j : Fin 6) (s t : ℝ) :
    writheDensity a i j s t = 0 := by
  rw [writheDensity, planar_triple_zero]
  · simp
  · simp [edgeVelocity, tangent_planar]
  · simp [edgeVelocity, tangent_planar]
  · simp [edge_planar]

/-- Polygonal Gauss writhe; coincident endpoints have zero totalized numerator. -/
noncomputable def writhe (a : ℝ) : ℝ :=
  (∑ i : Fin 6, ∑ j : Fin 6,
    ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, writheDensity a i j s t) / (4*Real.pi)

theorem writhe_zero (a : ℝ) : writhe a = 0 := by
  simp [writhe, writheDensity_zero]

theorem twist_add_writhe (a : ℝ) (n : ℤ) : twist n + writhe a = (n:ℝ) := by
  rw [twist_eq, writhe_zero, add_zero]

theorem framed_charge_scale (a b : ℝ) (n : ℤ) :
    twist n + writhe a = twist n + writhe b := by
  rw [twist_add_writhe, twist_add_writhe]

theorem framed_charge_neg (a : ℝ) (n : ℤ) :
    twist (-n) + writhe a = -(twist n + writhe a) := by
  rw [twist_add_writhe, twist_add_writhe, Int.cast_neg]

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

theorem charge_eq_normal_phase_winding (a : ℝ) (n : ℤ) :
    twist n + writhe a =
      (MeshWinding.windingNumber (1:ℝ) (FundamentalGroup.fromPath (.mk (MeshWinding.turnLoop (1:ℝ) n))) : ℝ) := by
  rw [twist_add_writhe, MeshWinding.windingNumber_turnLoop]

theorem normal_off_first (i : Fin 6) (hi : i ≠ 0) (n : ℤ) (t : ℝ) :
    normalField i n t = vertical := by
  simp [normalField, rate, hi, vertical]

theorem first_edge_contact (j : Fin 6) (s t : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : MeshHexWinding.edgePoint 0 s = MeshHexWinding.edgePoint j t) :
    (j = 0 ∧ s = t) ∨ s = 0 ∨ s = 1 := by
  have hq := congrArg MeshHexWinding.qCoord h
  have hr := congrArg MeshHexWinding.rCoord h
  rw [(MeshHexWinding.edgePoint_coords 0 s).1, (MeshHexWinding.edgePoint_coords j t).1] at hq
  rw [(MeshHexWinding.edgePoint_coords 0 s).2, (MeshHexWinding.edgePoint_coords j t).2] at hr
  fin_cases j <;> norm_num [MeshHexWinding.vertexIndex] at * <;> grind

theorem normal_agrees_on_edge_fibers (i j : Fin 6) (s t : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : MeshHexWinding.edgePoint i s = MeshHexWinding.edgePoint j t) (n : ℤ) :
    normalField i n s = normalField j n t := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      have hq := congrArg MeshHexWinding.qCoord h
      rw [(MeshHexWinding.edgePoint_coords 0 s).1, (MeshHexWinding.edgePoint_coords 0 t).1] at hq
      have hst : s = t := by norm_num [MeshHexWinding.vertexIndex] at hq; linarith
      rw [hst]
    · rcases first_edge_contact j s t hs ht h with hh | hh | hh
      · exact False.elim (hj hh.1)
      · rw [hh, normal_at_zero, normal_off_first j hj]
      · rw [hh, normal_at_one, normal_off_first j hj]
  · by_cases hj : j = 0
    · subst j
      rcases first_edge_contact i t s ht hs h.symm with hh | hh | hh
      · exact False.elim (hi hh.1)
      · rw [hh, normal_at_zero, normal_off_first i hi]
      · rw [hh, normal_at_one, normal_off_first i hi]
    · rw [normal_off_first i hi, normal_off_first j hj]

open unitInterval

abbrev EdgeDomain := Fin 6 × I

noncomputable def edgeParam (d : EdgeDomain) : MeshHexWinding.edges :=
  ⟨MeshHexWinding.edgePoint d.1 d.2,
    ⟨d.1,d.2,d.2.property.1,d.2.property.2,rfl⟩⟩

theorem edgeParam_surjective : Function.Surjective edgeParam := by
  rintro ⟨z,i,t,h0,h1,rfl⟩
  exact ⟨(i,⟨t,h0,h1⟩),rfl⟩

theorem edgeParam_continuous : Continuous edgeParam := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  apply Continuous.subtype_mk
  change Continuous (fun t : I => (1-(t:ℝ)) • MeshHexWinding.vertex i +
    (t:ℝ) • MeshHexWinding.vertex (i+1))
  fun_prop

theorem edgeParam_isQuotient : Topology.IsQuotientMap edgeParam :=
  Topology.IsQuotientMap.of_surjective_continuous edgeParam_surjective edgeParam_continuous

noncomputable def frameParam (n : ℤ) (d : EdgeDomain) : Vec := normalField d.1 n d.2

theorem frameParam_continuous (n : ℤ) : Continuous (frameParam n) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (continuous_iff_continuousAt.mpr
    (fun t => (normal_hasDerivAt i n t).continuousAt)).comp continuous_subtype_val

theorem frameParam_fibers (n : ℤ) (d e : EdgeDomain) (h : edgeParam d = edgeParam e) :
    frameParam n d = frameParam n e := by
  apply normal_agrees_on_edge_fibers d.1 e.1 d.2 e.2 d.2.property e.2.property
  exact congrArg Subtype.val h

noncomputable def selectedParam (p : MeshHexWinding.edges) : EdgeDomain :=
  (edgeParam_surjective p).choose

noncomputable def globalNormal (n : ℤ) (p : MeshHexWinding.edges) : Vec :=
  frameParam n (selectedParam p)

theorem globalNormal_edgeParam (n : ℤ) (d : EdgeDomain) :
    globalNormal n (edgeParam d) = frameParam n d := by
  apply frameParam_fibers
  exact (edgeParam_surjective (edgeParam d)).choose_spec

theorem globalNormal_continuous (n : ℤ) : Continuous (globalNormal n) := by
  apply edgeParam_isQuotient.continuous_iff.mpr
  have heq : globalNormal n ∘ edgeParam = frameParam n :=
    funext (globalNormal_edgeParam n)
  rw [heq]
  exact frameParam_continuous n

theorem globalNormal_unit (n : ℤ) (p : MeshHexWinding.edges) :
    dotProduct (globalNormal n p) (globalNormal n p) = 1 :=
  normal_unit (selectedParam p).1 n (selectedParam p).2

theorem globalNormal_perpendicular (n : ℤ) (i : Fin 6) (t : I) :
    dotProduct (tangent i) (globalNormal n (edgeParam (i,t))) = 0 := by
  rw [globalNormal_edgeParam]
  exact normal_perpendicular i n t

noncomputable def physicalHomeomorph (a : ℝ) (ha : 0 < a) :
    MeshHexWinding.edges ≃ₜ MeshHexWinding.actualCycle a :=
  (MeshHexWinding.scaleHomeomorph a ha).trans
    (MeshHexWinding.planeImageHomeomorph (MeshHexWinding.scaledEdges a))

noncomputable def normalOnActual (a : ℝ) (ha : 0 < a) (n : ℤ) :
    C(MeshHexWinding.actualCycle a, Vec) :=
  ⟨globalNormal n ∘ (physicalHomeomorph a ha).symm,
    (globalNormal_continuous n).comp (physicalHomeomorph a ha).symm.continuous⟩

theorem physicalHomeomorph_edgeParam (a : ℝ) (ha : 0 < a) (d : EdgeDomain) :
    ((physicalHomeomorph a ha (edgeParam d) : MeshHexWinding.actualCycle a) :
      EuclideanSpace ℝ (Fin 3)) = edge a d.1 d.2 := by
  change MeshHexWinding.toMeshPlane
    ((a:ℂ)*MeshHexWinding.edgePoint d.1 d.2) = edge a d.1 d.2
  exact (edge_eq_actual a d.1 d.2).symm

theorem normalOnActual_edgeParam (a : ℝ) (ha : 0 < a) (n : ℤ) (d : EdgeDomain) :
    normalOnActual a ha n (physicalHomeomorph a ha (edgeParam d)) = normalField d.1 n d.2 := by
  change globalNormal n ((physicalHomeomorph a ha).symm
    (physicalHomeomorph a ha (edgeParam d))) = _
  rw [(physicalHomeomorph a ha).symm_apply_apply, globalNormal_edgeParam]
  rfl

theorem normalOnActual_unit (a : ℝ) (ha : 0 < a) (n : ℤ)
    (p : MeshHexWinding.actualCycle a) :
    dotProduct (normalOnActual a ha n p) (normalOnActual a ha n p) = 1 :=
  globalNormal_unit n ((physicalHomeomorph a ha).symm p)

theorem normalOnActual_perpendicular (a : ℝ) (ha : 0 < a) (n : ℤ) (d : EdgeDomain) :
    dotProduct (tangent d.1)
      (normalOnActual a ha n (physicalHomeomorph a ha (edgeParam d))) = 0 := by
  rw [normalOnActual_edgeParam]
  exact normal_perpendicular d.1 n d.2

theorem different_framings_same_cycle : globalNormal (0:ℤ) ≠ globalNormal (1:ℤ) := by
  intro h
  let d : EdgeDomain := (0, ⟨1/4, by constructor <;> norm_num⟩)
  have he := congrArg (fun f => f (edgeParam d) 2) h
  rw [globalNormal_edgeParam, globalNormal_edgeParam] at he
  change normalField 0 0 (1/4) 2 = normalField 0 1 (1/4) 2 at he
  norm_num [normalField, rate,
    show 2*Real.pi*(1/4:ℝ) = Real.pi/2 by ring] at he

/-- A continuous closed normal field on the fixed actual cycle, with its
dimensionless edgewise twist-plus-writhe charge computed from the integrals. -/
theorem actual_framed_cycle_charge (a : ℝ) (ha : 0 < a) (n : ℤ) :
    Continuous (normalOnActual a ha n) ∧
    (∀ p : MeshHexWinding.actualCycle a,
      dotProduct (normalOnActual a ha n p) (normalOnActual a ha n p) = 1) ∧
    (∀ d : EdgeDomain, dotProduct (tangent d.1)
      (normalOnActual a ha n (physicalHomeomorph a ha (edgeParam d))) = 0) ∧
    twist n + writhe a = (n:ℝ) :=
  ⟨(normalOnActual a ha n).continuous, normalOnActual_unit a ha n,
    normalOnActual_perpendicular a ha n, twist_add_writhe a n⟩

end MeshFramedCycle

#print axioms MeshFramedCycle.scaled_unit_tangent
#print axioms MeshFramedCycle.normal_hasDerivAt
#print axioms MeshFramedCycle.normal_unit
#print axioms MeshFramedCycle.normal_perpendicular
#print axioms MeshFramedCycle.normal_glues
#print axioms MeshFramedCycle.twistDensity_eq_rate
#print axioms MeshFramedCycle.twist_eq
#print axioms MeshFramedCycle.writhe_zero
#print axioms MeshFramedCycle.twist_add_writhe
#print axioms MeshFramedCycle.charge_eq_normal_phase_winding
#print axioms MeshFramedCycle.edge_hasDerivAt
#print axioms MeshFramedCycle.edge_eq_actual
#print axioms MeshFramedCycle.globalNormal_continuous
#print axioms MeshFramedCycle.globalNormal_unit
#print axioms MeshFramedCycle.globalNormal_perpendicular
#print axioms MeshFramedCycle.physicalHomeomorph_edgeParam
#print axioms MeshFramedCycle.normalOnActual_perpendicular
#print axioms MeshFramedCycle.different_framings_same_cycle
#print axioms MeshFramedCycle.actual_framed_cycle_charge
#print axioms MeshFramedCycle.framed_charge_scale
#print axioms MeshFramedCycle.framed_charge_neg
