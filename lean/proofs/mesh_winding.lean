import Mathlib

/-!
# Integer winding from the covering of a phase circle

https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Homotopy/Lifting.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Covering/FundamentalGroupCircle.html

The pinned Mathlib has general covering-space monodromy, but not the newer
circle-winding convenience module. This file derives the integer from the
deck group already available at the pinned revision. The integer is defined
on homotopy classes, not assigned as an independent label to a strand.
Geometric realization in the actual mesh is a separate bridge.
-/

open unitInterval

namespace MeshWinding

/-- Integer multiples of the chosen positive phase period. -/
def multiples (p : ℝ) : ℤ →+ AddSubgroup.zmultiples p where
  toFun n := ⟨n • p, AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩
  map_zero' := by ext; simp
  map_add' m n := by ext; simp; ring

theorem multiples_bijective (p : ℝ) (hp : p ≠ 0) : Function.Bijective (multiples p) := by
  constructor
  · intro m n h
    have h' := congrArg Subtype.val h
    change m • p = n • p at h'
    rw [zsmul_eq_mul, zsmul_eq_mul] at h'
    exact Int.cast_injective (mul_right_cancel₀ hp h')
  · intro x
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    exact ⟨n, Subtype.ext hn⟩

noncomputable def multiplesEquiv (p : ℝ) (hp : p ≠ 0) :
    ℤ ≃+ AddSubgroup.zmultiples p :=
  AddEquiv.ofBijective (multiples p) (multiples_bijective p hp)

variable (p : ℝ) [hp : Fact (0 < p)]

/-- The covering-space classification, with phase origin zero. -/
noncomputable def windingIso :
    FundamentalGroup (AddCircle p) 0 ≃* Multiplicative ℤ :=
  ((AddCircle.isAddQuotientCoveringMap_coe p).fundamentalGroupEquiv
    ⟨0, by simp⟩).trans
      (MulOpposite.opMulEquiv.symm.trans
        (multiplesEquiv p hp.out.ne').symm.toMultiplicative)

/-- A homotopy-invariant integer; concatenation is addition of this integer. -/
noncomputable def windingNumber (γ : FundamentalGroup (AddCircle p) 0) : ℤ :=
  (windingIso p γ).toAdd

theorem windingNumber_mul (γ δ : FundamentalGroup (AddCircle p) 0) :
    windingNumber p (γ * δ) = windingNumber p γ + windingNumber p δ := by
  exact congrArg Multiplicative.toAdd ((windingIso p).map_mul γ δ)

theorem windingNumber_inv (γ : FundamentalGroup (AddCircle p) 0) :
    windingNumber p γ⁻¹ = -windingNumber p γ := by
  simp [windingNumber, map_inv]

theorem windingNumber_surjective : Function.Surjective (windingNumber p) := by
  intro n
  obtain ⟨γ, hγ⟩ := (windingIso p).surjective (Multiplicative.ofAdd n)
  exact ⟨γ, congrArg Multiplicative.toAdd hγ⟩

theorem windingNumber_homotopic (γ δ : Path (0 : AddCircle p) 0)
    (h : γ.Homotopic δ) :
    windingNumber p (FundamentalGroup.fromPath (.mk γ)) = windingNumber p (FundamentalGroup.fromPath (.mk δ)) := by
  exact congrArg (fun q => windingNumber p (FundamentalGroup.fromPath q)) (Path.Homotopic.Quotient.eq.mpr h)

/-- A real lift starting at zero and ending at n periods computes winding n. -/
theorem windingNumber_from_lift (γ : Path (0 : AddCircle p) 0) (f : C(I, ℝ))
    (hf : ((↑) : ℝ → AddCircle p) ∘ f = γ) (hzero : f 0 = 0)
    (n : ℤ) (hend : f 1 = n • p) : windingNumber p (FundamentalGroup.fromPath (.mk γ)) = n := by
  let cov := AddCircle.isAddQuotientCoveringMap_coe p
  have hflift : f = cov.isCoveringMap.liftPath γ 0 (by simp) :=
    (cov.isCoveringMap.eq_liftPath_iff' _).mpr ⟨hf, hzero⟩
  have hdeck : cov.fundamentalGroupToMulOpposite ⟨0, by simp⟩ (FundamentalGroup.fromPath (.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd (multiples p n)) := by
    apply cov.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    change n • p + 0 = cov.isCoveringMap.liftPath γ 0 _ 1
    rw [← hflift, hend, add_zero]
  have hresult : windingIso p (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd n := by
    change Multiplicative.ofAdd
      ((multiplesEquiv p hp.out.ne').symm
        (cov.fundamentalGroupToMulOpposite ⟨0, by simp⟩ (FundamentalGroup.fromPath (.mk γ))).unop.toAdd) = _
    rw [hdeck]
    exact congrArg Multiplicative.ofAdd ((multiplesEquiv p hp.out.ne').symm_apply_apply n)
  exact congrArg Multiplicative.toAdd hresult

/-- The explicit closed phase loop winding n times in either orientation. -/
def turnLoop (n : ℤ) : Path (0 : AddCircle p) 0 where
  toFun t := (n • ((t : ℝ) * p) : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [AddCircle.coe_period]

theorem windingNumber_turnLoop (n : ℤ) :
    windingNumber p (FundamentalGroup.fromPath (.mk (turnLoop p n))) = n := by
  apply windingNumber_from_lift p (turnLoop p n)
    ⟨fun t => n • ((t : ℝ) * p), by fun_prop⟩ rfl
  · simp
  · simp

/-- Changing the positive phase period preserves the normalized integer. -/
theorem turnLoop_scale (q : ℝ) [Fact (0 < q)] (n : ℤ) :
    windingNumber p (FundamentalGroup.fromPath (.mk (turnLoop p n))) = windingNumber q (FundamentalGroup.fromPath (.mk (turnLoop q n))) := by
  rw [windingNumber_turnLoop, windingNumber_turnLoop]

end MeshWinding

#print axioms MeshWinding.windingIso
#print axioms MeshWinding.windingNumber_mul
#print axioms MeshWinding.windingNumber_inv
#print axioms MeshWinding.windingNumber_homotopic
#print axioms MeshWinding.windingNumber_surjective
#print axioms MeshWinding.windingNumber_turnLoop
#print axioms MeshWinding.turnLoop_scale
