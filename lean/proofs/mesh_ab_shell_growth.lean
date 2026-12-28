import Mathlib

/-!
# Actual AB-stacked mesh shells

Unlike the unshifted `hcpBall` in `inv.lean`, this count includes the B hollow
on odd layers. Coordinates are in units of the basal edge length.

Mathlib's Euclidean norm and first-exit
construction (`Nat.find_spec`, `Nat.find_min`):
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/InnerProductSpace/PiL2.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Find.html
The dimensionless transfer is unit-step first exit plus finite-set injection.
-/

open Real Filter
open scoped BigOperators ENNReal Topology

namespace MeshABShell

noncomputable def site (q r k : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(q : ℝ) + (r : ℝ) / 2 + (k % 2 : ℤ) / 2,
     ((r : ℝ) / 2 + (k % 2 : ℤ) / 6) * √3,
     (k : ℝ) * (√6 / 3)]

theorem site_norm_sq (q r k : ℤ) :
    ‖site q r k‖ ^ 2 =
      ((q : ℝ) + (r : ℝ) / 2 + (k % 2 : ℤ) / 2) ^ 2 +
      3 * ((r : ℝ) / 2 + (k % 2 : ℤ) / 6) ^ 2 +
      2 / 3 * (k : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [site, Fin.sum_univ_succ, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  <;> ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

/-- Six basal and three sites on each adjacent layer, all in the AB mesh. -/
def twelve : Finset (ℤ×ℤ×ℤ) :=
  {(1,0,0), (-1,0,0), (0,1,0), (-1,1,0), (0,-1,0), (1,-1,0),
   (0,0,1), (-1,0,1), (0,-1,1), (0,0,-1), (-1,0,-1), (0,-1,-1)}

theorem twelve_card : twelve.card = 12 := by decide

theorem twelve_unit : ∀ p ∈ twelve, ‖site p.1 p.2.1 p.2.2‖ = 1 := by
  have hs : ∀ p ∈ twelve, ‖site p.1 p.2.1 p.2.2‖^2 = 1 := by
    norm_num [twelve, site_norm_sq]
  intro p hp
  have hh := hs p hp
  nlinarith [norm_nonneg (site p.1 p.2.1 p.2.2)]

/-- The lateral change has squared length 1/3 and the vertical change 2/3. -/
theorem strand_step (q r k : ℤ) : ‖site q r (k + 1) - site q r k‖ = 1 := by
  have hd : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hs : ‖site q r (k + 1) - site q r k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rcases hd with hd | hd
    all_goals
      have hn : (k + 1) % 2 = 1 - k % 2 := by omega
      simp [site, Fin.sum_univ_succ, hn, hd, mul_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
      <;> ring_nf <;> norm_num [Real.sq_sqrt]
  nlinarith [norm_nonneg (site q r (k+1) - site q r k)]

/-- A path with steps at most one cannot skip the shell `[R,R+1)`. -/
theorem first_entry {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (R : ℝ)
    (hzero : ‖u 0‖ < R) (hstep : ∀ n, ‖u (n+1) - u n‖ ≤ 1)
    (hex : ∃ n, R ≤ ‖u n‖) : ∃ n, R ≤ ‖u n‖ ∧ ‖u n‖ < R+1 := by
  classical
  let k := Nat.find hex
  have hk : R ≤ ‖u k‖ := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    exact (not_le_of_gt hzero) hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjk : j < k := by omega
  have hprev : ‖u j‖ < R := lt_of_not_ge (Nat.find_min hex hjk)
  refine ⟨k, hk, ?_⟩
  calc ‖u k‖ = ‖(u (j+1) - u j) + u j‖ := by rw [hj]; simp
    _ ≤ ‖u (j+1) - u j‖ + ‖u j‖ := norm_add_le _ _
    _ < R+1 := by linarith [hstep j]

theorem strand_unbounded (q r : ℤ) (R : ℕ) :
    ∃ k : ℕ, (R : ℝ) < ‖site q r k‖ := by
  refine ⟨2*(R+1), ?_⟩
  have hs := site_norm_sq q r (2*(R+1))
  push_cast at hs
  have hn := norm_nonneg (site q r (2*(R+1)))
  have hx := sq_nonneg ((q : ℝ) + (r : ℝ)/2 + ((2*((R:ℤ)+1))%2:ℤ)/2)
  have hy := sq_nonneg ((r : ℝ)/2 + ((2*((R:ℤ)+1))%2:ℤ)/6)
  push_cast
  nlinarith [sq_nonneg (R : ℝ)]

theorem pitch_eq : (√6 : ℝ) / 3 = √(2/3) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
  nlinarith [Real.sqrt_nonneg (6:ℝ), Real.sqrt_nonneg (2/3:ℝ)]

/-- A finite window that contains every point in the ball of radius `T`. -/
theorem coord_bound (q r k : ℤ) (T : ℝ) (hT : 0 ≤ T) (h : ‖site q r k‖ ≤ T) :
    |(q:ℝ)| ≤ 4*(T+1) ∧ |(r:ℝ)| ≤ 4*(T+1) ∧ |(k:ℝ)| ≤ 4*(T+1) := by
  have hd0 : (0:ℝ) ≤ (k%2:ℤ) := by exact_mod_cast Int.emod_nonneg k (by norm_num : (2:ℤ) ≠ 0)
  have hd1 : ((k%2:ℤ):ℝ) ≤ 1 := by
    have hh : k%2 ≤ 1 := by omega
    exact_mod_cast hh
  have hs := site_norm_sq q r k
  have hn2 : ‖site q r k‖ ^ 2 ≤ T^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hx0 := sq_nonneg ((q:ℝ)+(r:ℝ)/2+(k%2:ℤ)/2)
  have hy0 := sq_nonneg ((r:ℝ)/2+(k%2:ℤ)/6)
  have hk0 := sq_nonneg (k:ℝ)
  have hx := abs_le_of_sq_le_sq' (show ((q:ℝ)+(r:ℝ)/2+(k%2:ℤ)/2)^2 ≤ T^2 by linarith) hT
  have hy := abs_le_of_sq_le_sq' (show ((r:ℝ)/2+(k%2:ℤ)/6)^2 ≤ T^2 by linarith) hT
  have hk := abs_le_of_sq_le_sq' (show (k:ℝ)^2 ≤ (2*T)^2 by nlinarith) (by linarith : 0 ≤ 2*T)
  simp only [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

def indexBox (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(N:ℤ)) N).product
    ((Finset.Icc (-(N:ℤ)) N).product (Finset.Icc (-(N:ℤ)) N))

/-- Closed inner and open outer radius: the shell is `[R,R+1)`. -/
noncomputable def shell (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (indexBox (4*(R+2))).filter (fun p => (R:ℝ) ≤ ‖site p.1 p.2.1 p.2.2‖ ∧
    ‖site p.1 p.2.1 p.2.2‖ < (R:ℝ)+1)

/-- The finite window loses no shell point. -/
theorem mem_shell (R : ℕ) (q r k : ℤ) :
    (q,r,k) ∈ shell R ↔ (R:ℝ) ≤ ‖site q r k‖ ∧ ‖site q r k‖ < (R:ℝ)+1 := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_, h⟩
    obtain ⟨hq,hr,hk⟩ := coord_bound q r k ((R:ℝ)+1) (by positivity) h.2.le
    simp only [indexBox, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    have hq' : |q| ≤ (4*(R+2):ℕ) := by exact_mod_cast hq
    have hr' : |r| ≤ (4*(R+2):ℕ) := by exact_mod_cast hr
    have hk' : |k| ≤ (4*(R+2):ℕ) := by exact_mod_cast hk
    exact ⟨abs_le.mp hq', abs_le.mp hr', abs_le.mp hk'⟩

theorem basal_inside (R m q r : ℕ) (hR : 1 ≤ R) (hm : 2*m ≤ R) (hq : q ≤ m) (hr : r ≤ m) :
    ‖site q r 0‖ < (R:ℝ) := by
  have hs := site_norm_sq q r 0
  norm_num at hs
  have hq' : (q:ℝ) ≤ m := by exact_mod_cast hq
  have hr' : (r:ℝ) ≤ m := by exact_mod_cast hr
  have hm' : 2*(m:ℝ) ≤ R := by exact_mod_cast hm
  have hqr : (q:ℝ)*(r:ℝ) ≤ (m:ℝ)^2 := by
    simpa [pow_two] using mul_le_mul hq' hr' (Nat.cast_nonneg r) (Nat.cast_nonneg m)
  have hqq := pow_le_pow_left₀ (Nat.cast_nonneg q) hq' 2
  have hrr := pow_le_pow_left₀ (Nat.cast_nonneg r) hr' 2
  have hmm := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*m) hm' 2
  have hRp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hn2 : ‖site q r 0‖^2 < (R:ℝ)^2 := by nlinarith [sq_pos_of_pos hRp]
  exact (sq_lt_sq₀ (norm_nonneg _) (Nat.cast_nonneg R)).mp hn2

theorem strand_hits_shell (R m q r : ℕ) (hR : 1 ≤ R) (hm : 2*m ≤ R) (hq : q ≤ m) (hr : r ≤ m) :
    ∃ k : ℕ, ((q:ℤ),(r:ℤ),(k:ℤ)) ∈ shell R := by
  obtain ⟨k,hk⟩ := first_entry (fun k : ℕ => site q r k) (R:ℝ)
    (basal_inside R m q r hR hm hq hr)
    (fun k => by exact le_of_eq (by simpa only [Nat.cast_add, Nat.cast_one] using strand_step q r k))
    (by obtain ⟨k,hk⟩ := strand_unbounded q r R; exact ⟨k,hk.le⟩)
  exact ⟨k, (mem_shell R q r k).mpr hk⟩

/-- A different pair of basal indices gives a different point of the shell.
This is an actual AB-shell lower bound, without a density model or fit. -/
theorem shell_card_lower (R m : ℕ) (hR : 1 ≤ R) (hm : 2*m ≤ R) :
    (m+1)^2 ≤ (shell R).card := by
  classical
  let s := (Finset.range (m+1)).product (Finset.range (m+1))
  have hex : ∀ p ∈ s, ∃ k : ℕ, ((p.1:ℤ),(p.2:ℤ),(k:ℤ)) ∈ shell R := by
    intro p hp
    have hh := Finset.mem_product.mp hp
    exact strand_hits_shell R m p.1 p.2 hR hm (by simpa using Finset.mem_range.mp hh.1)
      (by simpa using Finset.mem_range.mp hh.2)
  choose f hf using hex
  let g : s → shell R := fun p => ⟨((p.val.1:ℤ),(p.val.2:ℤ),(f p.val p.property:ℤ)), hf p.val p.property⟩
  have hg : Function.Injective g := by
    intro p t h
    have hv := congrArg Subtype.val h
    dsimp [g] at hv
    have hq' : (p.val.1:ℤ) = (t.val.1:ℤ) := congrArg Prod.fst hv
    have hr' : (p.val.2:ℤ) = (t.val.2:ℤ) := congrArg (fun z : ℤ×ℤ×ℤ => z.2.1) hv
    have hq : p.val.1 = t.val.1 := by exact_mod_cast hq'
    have hr : p.val.2 = t.val.2 := by exact_mod_cast hr'
    exact Subtype.ext (Prod.ext hq hr)
  have hc := Finset.card_le_card_of_injective hg
  simpa [s, Finset.card_product, Finset.card_range, pow_two] using hc

theorem shell_card_lower_radius (R : ℕ) (hR : 1 ≤ R) : (R/2+1)^2 ≤ (shell R).card :=
  shell_card_lower R (R/2) hR (by omega)

/-- A conservative separation bound, sufficient for packing radius 1/4. -/
theorem site_separated (p t : ℤ×ℤ×ℤ) (hne : p ≠ t) :
    (1:ℝ)/2 ≤ ‖site p.1 p.2.1 p.2.2 - site t.1 t.2.1 t.2.2‖ := by
  by_contra hh
  have hh' := lt_of_not_ge hh
  let v := site p.1 p.2.1 p.2.2 - site t.1 t.2.1 t.2.2
  have hp : (1:ℝ)/2 < √6/3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤6), Real.sqrt_nonneg (6:ℝ)]
  have hz := PiLp.norm_apply_le v (2:Fin 3)
  have hez : v (2:Fin 3) = ((p.2.2:ℝ)-(t.2.2:ℝ))*(√6/3) := by simp [v,site]; ring
  rw [hez, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ)<√6/3)] at hz
  have hk : p.2.2 = t.2.2 := by
    by_contra hc
    have hi : (1:ℤ) ≤ |p.2.2-t.2.2| := by
      have hhabs : (0:ℤ) < |p.2.2-t.2.2| := abs_pos.mpr (sub_ne_zero.mpr hc)
      omega
    have hi' : (1:ℝ) ≤ |(p.2.2:ℝ)-(t.2.2:ℝ)| := by exact_mod_cast hi
    have hl := mul_le_mul_of_nonneg_right hi' (by positivity : (0:ℝ)≤√6/3)
    dsimp [v] at hz
    nlinarith
  have hy := PiLp.norm_apply_le v (1:Fin 3)
  have hey : v (1:Fin 3) = ((p.2.1:ℝ)-(t.2.1:ℝ))*(√3/2) := by simp [v,site,hk]; ring
  rw [hey, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ)<√3/2)] at hy
  have hr : p.2.1 = t.2.1 := by
    by_contra hc
    have hi : (1:ℤ) ≤ |p.2.1-t.2.1| := by
      have hhabs : (0:ℤ) < |p.2.1-t.2.1| := abs_pos.mpr (sub_ne_zero.mpr hc)
      omega
    have hi' : (1:ℝ) ≤ |(p.2.1:ℝ)-(t.2.1:ℝ)| := by exact_mod_cast hi
    have hl := mul_le_mul_of_nonneg_right hi' (by positivity : (0:ℝ)≤√3/2)
    have hp' : (1:ℝ)/2 < √3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sqrt_nonneg (3:ℝ)]
    dsimp [v] at hy
    nlinarith
  have hx := PiLp.norm_apply_le v (0:Fin 3)
  have hex : v (0:Fin 3) = (p.1:ℝ)-(t.1:ℝ) := by simp [v,site,hk,hr]
  rw [hex, Real.norm_eq_abs] at hx
  have hq : p.1 = t.1 := by
    by_contra hc
    have hi : (1:ℤ) ≤ |p.1-t.1| := by
      have hhabs : (0:ℤ) < |p.1-t.1| := abs_pos.mpr (sub_ne_zero.mpr hc)
      omega
    have hi' : (1:ℝ) ≤ |(p.1:ℝ)-(t.1:ℝ)| := by exact_mod_cast hi
    dsimp [v] at hx
    linarith
  exact hne (Prod.ext hq (Prod.ext hr hk))

theorem site_injective : Function.Injective (fun p : ℤ×ℤ×ℤ => site p.1 p.2.1 p.2.2) := by
  intro p t h
  by_contra hne
  have hh := site_separated p t hne
  change site p.1 p.2.1 p.2.2 = site t.1 t.2.1 t.2.2 at h
  rw [h, sub_self, norm_zero] at hh
  norm_num at hh

/-! The upper bound transfers the disjoint-ball proof in
https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.html
(web retrieval 2026-10-30). Balls of radius 1/4 around 1/2-separated shell
points fit between radii `R-1/4` and `R+5/4`. The common unit-ball volume
cancels, leaving only a difference of cubes and the dimensionless count. -/

theorem shell_packing_bound {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3)) (R : ℝ) (hR : 1 ≤ R)
    (hs : ∀ i ∈ s, R ≤ ‖f i‖ ∧ ‖f i‖ ≤ R+1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (1:ℝ)/2 ≤ ‖f i-f j‖) :
    (s.card:ℝ) ≤ 1024*R^2 := by
  classical
  open MeasureTheory Metric Set in
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  let A := ⋃ i ∈ s, Metric.ball (f i) (1/4:ℝ)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (R-1/4)
  let C := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (R+5/4)
  have hD : Set.PairwiseDisjoint (s : Set ι) (fun i => Metric.ball (f i) (1/4:ℝ)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have hh := hsep i hi j hj hij
    linarith
  have hAC : A ⊆ C := by
    refine Set.iUnion₂_subset fun i hi => ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith [(hs i hi).2]
  have hBC : B ⊆ C := Metric.ball_subset_ball (by linarith)
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    have ha : ‖x-f i‖ < 1/4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hb' : ‖x‖ < R-1/4 := by simpa only [B, Metric.mem_ball, dist_zero_right] using hb
    have hh : ‖f i‖ ≤ ‖x-f i‖+‖x‖ := by
      have h := norm_add_le (f i-x) x
      simpa only [sub_add_cancel, norm_sub_rev] using h
    linarith [(hs i hi).1]
  have hvol : μ A + μ B ≤ μ C := by
    rw [← MeasureTheory.measure_union hAB (by exact Metric.isOpen_ball.measurableSet)]
    exact MeasureTheory.measure_mono (Set.union_subset hAC hBC)
  have hA : μ A = (s.card:ℝ≥0∞) * ENNReal.ofReal ((1/4:ℝ)^3) * μ (Metric.ball 0 1) := by
    dsimp [A]
    rw [MeasureTheory.measure_biUnion_finset hD (fun _ _ => Metric.isOpen_ball.measurableSet)]
    simp only [μ.addHaar_ball_of_pos _ (by norm_num : (0:ℝ)<1/4),
      finrank_euclideanSpace, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hB : μ B = ENNReal.ofReal ((R-1/4)^3) * μ (Metric.ball 0 1) := by
    simpa only [B, finrank_euclideanSpace, Fintype.card_fin] using
      μ.addHaar_ball_of_pos 0 (by linarith : (0:ℝ)<R-1/4)
  have hC : μ C = ENNReal.ofReal ((R+5/4)^3) * μ (Metric.ball 0 1) := by
    simpa only [C, finrank_euclideanSpace, Fintype.card_fin] using
      μ.addHaar_ball_of_pos 0 (by linarith : (0:ℝ)<R+5/4)
  rw [hA,hB,hC, ← add_mul] at hvol
  have hc := (ENNReal.mul_le_mul_iff_left
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne'
    MeasureTheory.measure_ball_lt_top.ne).mp hvol
  have hr := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ (R+5/4)^3) hc
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤(1/4)^3),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith : (0:ℝ)≤R-1/4) 3)] at hr
  have hpoly : (s.card:ℝ) ≤ 288*R^2+288*R+126 := by nlinarith
  nlinarith [sq_nonneg (R-1), mul_nonneg (sub_nonneg.mpr hR) (by linarith : 0 ≤ R)]

theorem shell_card_upper (R : ℕ) (hR : 1 ≤ R) :
    ((shell R).card:ℝ) ≤ 1024*(R:ℝ)^2 := by
  apply shell_packing_bound (shell R) (fun p => site p.1 p.2.1 p.2.2) (R:ℝ)
    (by exact_mod_cast hR)
  · intro p hp
    exact ⟨((mem_shell R p.1 p.2.1 p.2.2).mp hp).1, ((mem_shell R p.1 p.2.1 p.2.2).mp hp).2.le⟩
  · intro p _ t _ hne
    exact site_separated p t hne

theorem shell_card_quadratic (R : ℕ) (hR : 1 ≤ R) :
    (R:ℝ)^2/4 ≤ ((shell R).card:ℝ) ∧ ((shell R).card:ℝ) ≤ 1024*(R:ℝ)^2 := by
  refine ⟨?_, shell_card_upper R hR⟩
  have hl : ((R/2+1:ℕ):ℝ)^2 ≤ ((shell R).card:ℝ) := by exact_mod_cast shell_card_lower_radius R hR
  have hf : R ≤ 2*(R/2+1) := by omega
  have hf' : (R:ℝ) ≤ 2*((R/2+1:ℕ):ℝ) := by exact_mod_cast hf
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg R) hf' 2
  nlinarith

/-! Logarithmic squeeze source, retrieved 2026-10-30:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html
Only `log C / log R → 0` is transferred; the shell coefficients come from
the verified geometric estimates above. -/

theorem shell_log_bounds (R : ℕ) (hR : 2 ≤ R) :
    2-log 4/log (R:ℝ) ≤ log ((shell R).card:ℝ)/log (R:ℝ) ∧
    log ((shell R).card:ℝ)/log (R:ℝ) ≤ 2+log 1024/log (R:ℝ) := by
  obtain ⟨hl,hu⟩ := shell_card_quadratic R (by omega)
  have hr : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hp : (0:ℝ) < R := by linarith
  have hc : (0:ℝ) < (shell R).card := lt_of_lt_of_le (by positivity : (0:ℝ)<(R:ℝ)^2/4) hl
  have hlog := Real.log_pos hr
  have hll := Real.log_le_log (by positivity : (0:ℝ)<(R:ℝ)^2/4) hl
  have hlu := Real.log_le_log hc hu
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hll
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlu
  norm_num only [Nat.cast_ofNat] at hll hlu
  constructor
  · apply (le_div_iff₀ hlog).mpr
    have he : (2-log 4/log (R:ℝ))*log (R:ℝ) = 2*log (R:ℝ)-log 4 := by
      field_simp
    rw [he]
    exact hll
  · apply (div_le_iff₀ hlog).mpr
    have he : (2+log 1024/log (R:ℝ))*log (R:ℝ) = 2*log (R:ℝ)+log 1024 := by
      field_simp
    rw [he]
    linarith

/-- The actual AB unit-shell count has dimensionless growth exponent 2. -/
theorem shell_log_exponent_tendsto :
    Tendsto (fun R : ℕ => log ((shell R).card:ℝ)/log (R:ℝ)) atTop (𝓝 2) := by
  have hlog : Tendsto (fun R : ℕ => log (R:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun R : ℕ => 2-log 4/log (R:ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).sub
      ((tendsto_const_nhds (x := log 4)).div_atTop hlog)
  have hu : Tendsto (fun R : ℕ => 2+log 1024/log (R:ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).add
      ((tendsto_const_nhds (x := log 1024)).div_atTop hlog)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 2] with R hR
    exact (shell_log_bounds R hR).1
  · filter_upwards [eventually_ge_atTop 2] with R hR
    exact (shell_log_bounds R hR).2

theorem inverse_shell_log_exponent_tendsto :
    Tendsto (fun R : ℕ => log (1/((shell R).card:ℝ))/log (R:ℝ)) atTop (𝓝 (-2)) := by
  simpa [Real.log_div, neg_div] using shell_log_exponent_tendsto.neg

/-- Count the same physical shell after changing the basal edge length to `a`.
Both radii and the shell width scale with the mesh. -/
noncomputable def scaledShell (a : ℝ) (R : ℕ) : Finset (ℤ×ℤ×ℤ) :=
  (indexBox (4*(R+2))).filter (fun p =>
    a*(R:ℝ) ≤ ‖a • site p.1 p.2.1 p.2.2‖ ∧
    ‖a • site p.1 p.2.1 p.2.2‖ < a*((R:ℝ)+1))

theorem scaledShell_eq (a : ℝ) (ha : 0 < a) (R : ℕ) : scaledShell a R = shell R := by
  classical
  ext p
  simp only [scaledShell, shell, Finset.mem_filter, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  rw [mul_le_mul_iff_right₀ ha, mul_lt_mul_iff_right₀ ha]

/-- The shell exponent is a dimensionless invariant of this AB mesh. -/
theorem scaled_inverse_shell_exponent (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℕ => log (1/((scaledShell a R).card:ℝ))/log (R:ℝ))
      atTop (𝓝 (-2)) := by
  simpa only [scaledShell_eq a ha] using inverse_shell_log_exponent_tendsto

end MeshABShell

#print axioms MeshABShell.site_norm_sq
#print axioms MeshABShell.twelve_card
#print axioms MeshABShell.twelve_unit
#print axioms MeshABShell.strand_step
#print axioms MeshABShell.first_entry
#print axioms MeshABShell.strand_unbounded
#print axioms MeshABShell.pitch_eq
#print axioms MeshABShell.mem_shell
#print axioms MeshABShell.shell_card_lower_radius
#print axioms MeshABShell.site_injective
#print axioms MeshABShell.shell_packing_bound
#print axioms MeshABShell.shell_card_upper
#print axioms MeshABShell.shell_card_quadratic
#print axioms MeshABShell.shell_log_exponent_tendsto
#print axioms MeshABShell.inverse_shell_log_exponent_tendsto
#print axioms MeshABShell.scaledShell_eq
#print axioms MeshABShell.scaled_inverse_shell_exponent
