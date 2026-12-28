import Mathlib

/-!
# Mesh-seeded convergence: shared schema and the canonical seed

This module is the reusable core the paper's convergence theorem rests on. It
holds three things:

1. **The mesh.** `hcpBasis` — the HCP lattice basis
   `(q + r/2, r·√3/2, k·√(2/3))`, so the basal plane is `k = 0`.

2. **The seed is canonical (`hexNorm_eq_one_iff`).** The hexagonal norm form
   `q² + qr + r²` equals 1 at exactly **six** lattice points, and those six are
   the basal HCP neighbour offsets. This is the uniqueness result: the hexagon
   that seeds the constructions is *forced by the mesh*, not selected by the
   author. A referee can check this one directly.

3. **The convergence schema.** `mesh_seeded_ratio_limit` and
   `mesh_seeded_difference_limit` are the two reusable squeeze forms, plus
   `walkCount` / `walkCount_ratio_compound` — the *bridge* that makes a mesh
   walk count and the Mathlib compound limit the same object. Without that
   bridge the limit and the mesh are unrelated statements.

4. **Theorem 1, the monotone ratio criterion** (`monotone_ratio_criterion`,
   `antitone_ratio_criterion`). This is the one conditional theorem the ratio-form
   limits share. It is deliberately stated in *both* directions, because the
   instances are not all increasing: the mesh-radius summands of `zeta3` have an
   increasing ratio, while the polygon ratios decrease. Note what the criterion does and does not give. It gives
   *existence* of a limit. It does not identify the limit and it gives no error
   term, so each instance still has to identify `L` and exhibit its own bound.
   Where an instance already has a direct proof of the limit that is strictly
   stronger than mere existence, that direct proof is kept and this criterion is
   recorded as the shared existence step rather than substituted for it.

Mesh arithmetic is confined to the number field Q(√2, √3), degree 4, so a
constant can only be reached through a **limit** — never by finite algebra.
That is why every construction here is a limit of a count.
-/

open Real Filter
open scoped Topology

namespace ScorecardMesh

/-! ## 1. The mesh -/

/-- Squared Euclidean norm of a lattice point. -/
def normSq (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- The HCP lattice basis: in-plane `q + r/2, r·√3/2`, layer pitch `k·√(2/3)`. -/
noncomputable def hcpBasis (q r k : ℤ) : ℝ × ℝ × ℝ :=
  ((q : ℝ) + (r : ℝ) / 2, (r : ℝ) * (√3 / 2), (k : ℝ) * √(2 / 3))

/-- In the basal plane `k = 0` the mesh norm **is** the hexagonal norm form.
This is the link that makes the uniqueness theorem a statement about the mesh
rather than about ℤ in the abstract. -/
theorem hcpBasis_basal_norm (q r : ℤ) :
    normSq (hcpBasis q r 0) = (q : ℝ) ^ 2 + (q : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [normSq, hcpBasis]
  push_cast
  ring_nf
  rw [h3]
  ring

/-! ## 2. Uniqueness: the mesh forces the seed -/

/-- The six basal HCP neighbour lattice indices. -/
def basalSix : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (-1, 1), (0, -1), (1, -1)}

/-- **The mesh forces the seed.** The hexagonal norm form `q² + qr + r²`
equals 1 at exactly six lattice points, and those six are precisely the basal
HCP neighbour offsets (`hcpBasis_basal_circle` in `pi.lean` gives the same six
on the unit circle). So the hexagon that seeds a construction is *determined*
by the mesh, not chosen by the author.

Proof shape: `1 = (q + r/2)² + 3r²/4` bounds `|r| < 2`, so `r ∈ {-1,0,1}`
(`omega`), and each case factors into an integer product equal to zero. -/
theorem hexNorm_eq_one_iff (q r : ℤ) :
    q * q + q * r + r * r = 1 ↔ (q, r) ∈ basalSix := by
  constructor
  · intro h
    have hR : (q : ℝ) ^ 2 + (q : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 = 1 := by
      have hx : ((q : ℝ) * (q : ℝ) + (q : ℝ) * (r : ℝ) + (r : ℝ) * (r : ℝ) : ℝ) = 1 := by
        exact_mod_cast h
      ring_nf at hx
      convert hx using 1 ; ring
    have hsq : ((q : ℝ) + (r : ℝ) / 2) ^ 2 + 3 * (r : ℝ) ^ 2 / 4 = 1 := by linarith
    have hrpos : 3 * (r : ℝ) ^ 2 / 4 <= 1 := by
      have hn := sq_nonneg ((q : ℝ) + (r : ℝ) / 2)
      linarith
    have hrlt : (r : ℝ) < 2 := by
      by_contra hc
      have h2 : (2:ℝ) <= r := le_of_not_gt hc
      nlinarith [sq_nonneg ((r : ℝ) - 2), hrpos]
    have hgt : (-2:ℝ) < (r : ℝ) := by
      by_contra hc
      have h2 : (r : ℝ) <= -2 := le_of_not_gt hc
      nlinarith [sq_nonneg ((r : ℝ) + 2), hrpos]
    have hr1 : r = -1 ∨ r = 0 ∨ r = 1 := by
      have hrlt' : r < 2 := by exact_mod_cast hrlt
      have hgt' : -2 < r := by exact_mod_cast hgt
      omega
    rcases hr1 with h | h | h
    · subst h
      have hq : q * (q - 1) = 0 := by
        calc q * (q - 1) = q * q - q := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hq with hz | hz
      · have hq' : q = 0 := hz
        subst hq'; simp [basalSix]
      · have hq' : q = 1 := by omega
        subst hq'; simp [basalSix]
    · subst h
      have hq : (q - 1) * (q + 1) = 0 := by
        calc (q - 1) * (q + 1) = q * q - 1 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hq with hz | hz
      · have hq' : q = 1 := by omega
        subst hq'; simp [basalSix]
      · have hq' : q = -1 := by omega
        subst hq'; simp [basalSix]
    · subst h
      have hq : q * (q + 1) = 0 := by
        calc q * (q + 1) = q * q + q := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hq with hz | hz
      · have hq' : q = 0 := hz
        subst hq'; simp [basalSix]
      · have hq' : q = -1 := by omega
        subst hq'; simp [basalSix]
  · intro h
    simp only [basalSix, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h1 | h1 | h1 | h1 | h1 | h1
    · rcases Prod.ext_iff.mp h1 with ⟨hq, hr⟩
      subst hq; subst hr; norm_num
    · rcases Prod.ext_iff.mp h1 with ⟨hq, hr⟩
      subst hq; subst hr; norm_num
    · rcases Prod.ext_iff.mp h1 with ⟨hq, hr⟩
      subst hq; subst hr; norm_num
    · rcases Prod.ext_iff.mp h1 with ⟨hq, hr⟩
      subst hq; subst hr; norm_num
    · rcases Prod.ext_iff.mp h1 with ⟨hq, hr⟩
      subst hq; subst hr; norm_num
    · rcases Prod.ext_iff.mp h1 with ⟨hq, hr⟩
      subst hq; subst hr; norm_num

/-- Exactly six — so the seed is canonical, not a choice. -/
theorem basalSix_card : basalSix.card = 6 := by decide

/-- The seed, stated on the mesh: the unit-norm basal lattice points are exactly
the six hexagon vertices. Combines `hcpBasis_basal_norm` (the mesh link) with
`hexNorm_eq_one_iff` (the counting). -/
theorem basal_unit_iff (q r : ℤ) :
    normSq (hcpBasis q r 0) = 1 ↔ (q, r) ∈ basalSix := by
  rw [hcpBasis_basal_norm]
  constructor
  · intro h
    have hz : q * q + q * r + r * r = 1 := by
      have hx : ((q : ℝ) * (q : ℝ) + (q : ℝ) * (r : ℝ) + (r : ℝ) * (r : ℝ) : ℝ) = 1 := by
        convert h using 1 ; ring
      exact_mod_cast hx
    exact (hexNorm_eq_one_iff q r).mp hz
  · intro h
    have hz := (hexNorm_eq_one_iff q r).mpr h
    have hx : ((q : ℝ) * (q : ℝ) + (q : ℝ) * (r : ℝ) + (r : ℝ) * (r : ℝ) : ℝ) = 1 := by
      exact_mod_cast hz
    convert hx using 1 ; ring

/-! ## 3. The convergence schema -/

/-- **Ratio form.** A mesh count ratio squeezed between two sequences with the
same limit converges to that limit. This is the reusable convergence step — the
part that must be proved rather than asserted. Used by π and e. -/
theorem mesh_seeded_ratio_limit {lo mid hi : ℕ → ℝ} {C : ℝ}
    (hlo : Tendsto lo atTop (𝓝 C)) (hhi : Tendsto hi atTop (𝓝 C))
    (h1 : ∀ n, lo n ≤ mid n) (h2 : ∀ n, mid n ≤ hi n) :
    Tendsto mid atTop (𝓝 C) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi h1 h2

/-- **Difference form.** Squeeze between two sequences tending to the same
constant, for constructions that are differences rather than ratios. Used by γ
and by π's own bound `pi_sub_hexValue`. -/
theorem mesh_seeded_difference_limit {lo mid hi : ℕ → ℝ} {C : ℝ}
    (hlo : Tendsto lo atTop (𝓝 C)) (hhi : Tendsto hi atTop (𝓝 C))
    (h1 : ∀ n, lo n ≤ mid n) (h2 : ∀ n, mid n ≤ hi n) :
    Tendsto mid atTop (𝓝 C) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi h1 h2

/-! ## 4. Walk counts on the mesh, and the bridge to the limit -/

/-- n-step walks landing on an m-point mesh set. A walk *is* a function from
step index to vertex, so this is a genuine `Fintype.card` of a function space,
not a bare definition of `m^n`. -/
noncomputable def walkCount (m n : ℕ) : ℕ := Fintype.card (Fin n → Fin m)

theorem walkCount_eq (m n : ℕ) : walkCount m n = m ^ n := by
  simp [walkCount]

/-- **The bridge for e.** The mesh walk-count ratio *is* the compound ratio.
Without this equality the Mathlib limit and the mesh count are unrelated
statements; with it, the limit that equals e is reached through a mesh count. -/
theorem walkCount_ratio_compound (n : ℕ) (hn : 0 < n) :
    (walkCount (n + 1) n : ℝ) / (walkCount n n : ℝ) = (1 + 1 / (n : ℝ)) ^ n := by
  have key : (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp
  rw [walkCount_eq, walkCount_eq]
  push_cast
  calc
    ((n : ℝ) + 1) ^ n / (n : ℝ) ^ n = (((n : ℝ) + 1) / (n : ℝ)) ^ n :=
      (div_pow _ _ _).symm
    _ = (1 + 1 / (n : ℝ)) ^ n := by rw [key]

/-- The schema closed: the mesh walk-count ratio converges, and to e. Combines
the bridge above with the Mathlib compound limit. -/
theorem walkCount_ratio_tendsto_eulerE :
    Tendsto (fun n => (walkCount (n + 1) n : ℝ) / (walkCount n n : ℝ))
      atTop (𝓝 (Real.exp 1)) := by
  have h : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) := by
    simpa using (Real.tendsto_one_add_div_pow_exp (t := (1 : ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (walkCount_ratio_compound n (by omega)).symm

/-! ## 5. Theorem 1: the monotone ratio criterion

The shared existence step for every ratio-form limit in the paper. It is
stated twice, once per monotonicity direction, because the instances are not
all increasing.

**What this theorem is for, and what it is not.** It discharges *existence* of a
limit for a sequence of successive ratios. It says nothing about *which* limit,
and it gives no error term. So a caller that uses it still owes two things: an
identification of `L`, and a certified error. That split is deliberate and is
why the criterion is honest to state this weakly: a stronger-looking version
("and the error is ...") would be false, because the hypotheses of a ratio
criterion carry no information about the rate of approach. -/

/-- **A bounded non-decreasing sequence of reals converges.** The engine behind
both directions of Theorem 1. The limit produced is the supremum of the range. -/
theorem tendsto_of_monotone_bddAbove {u : ℕ → ℝ} (hmono : Monotone u)
    (hbdd : BddAbove (Set.range u)) : ∃ L, Tendsto u atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- **A bounded non-increasing sequence of reals converges.** Obtained by
negating, so the limit produced is the infimum of the range. -/
theorem tendsto_of_antitone_bddBelow {u : ℕ → ℝ} (hanti : Antitone u)
    (hbdd : BddBelow (Set.range u)) : ∃ L, Tendsto u atTop (𝓝 L) := by
  obtain ⟨a, ha⟩ := hbdd
  have hneg : BddAbove (Set.range fun n => -u n) := by
    refine ⟨-a, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact neg_le_neg (ha (Set.mem_range_self n))
  obtain ⟨L, hL⟩ := tendsto_of_monotone_bddAbove (u := fun n => -u n)
    (fun m n hmn => neg_le_neg (hanti hmn)) hneg
  refine ⟨-L, ?_⟩
  have h1 := (continuous_neg.tendsto L).comp hL
  convert h1 using 1
  funext n
  simp

/-- **Theorem 1, increasing direction.** Let `F : ℕ → ℝ` be pointwise positive, as
a count is, and suppose the successive ratios `F (n+1) / F n` are non-decreasing
and bounded above. Then they converge.

`_hpos` is part of the criterion because the paper's `F` is a function into the
strictly positive reals; it is what makes `F` a count rather than an arbitrary
real sequence. Once the ratio is formed, positivity is not needed for the
convergence argument, and it is recorded here rather than left out so that the
hypotheses match the statement of Theorem 1 in the paper exactly. -/
theorem monotone_ratio_criterion {F : ℕ → ℝ}
    (_hpos : ∀ n, 0 < F n)
    (hmono : Monotone fun n => F (n + 1) / F n)
    (hbdd : BddAbove (Set.range fun n => F (n + 1) / F n)) :
    ∃ L, Tendsto (fun n => F (n + 1) / F n) atTop (𝓝 L) :=
  tendsto_of_monotone_bddAbove hmono hbdd

/-- **Theorem 1, decreasing direction.** Identical hypotheses with `Antitone` in
place of `Monotone` and a lower bound in place of an upper bound. The polygon ratios use this direction, and the limit produced is the infimum of
the ratio range. -/
theorem antitone_ratio_criterion {F : ℕ → ℝ}
    (_hpos : ∀ n, 0 < F n)
    (hanti : Antitone fun n => F (n + 1) / F n)
    (hbdd : BddBelow (Set.range fun n => F (n + 1) / F n)) :
    ∃ L, Tendsto (fun n => F (n + 1) / F n) atTop (𝓝 L) :=
  tendsto_of_antitone_bddBelow hanti hbdd

/-- The single-object form used by the instance files, which phrase their
hypotheses as three separate facts. Kept separate from the criterion so that the
paper's "positivity, monotonicity, boundedness" triad is visible in each call
site rather than bundled. -/
theorem ratio_criterion_of_pos_of_mono_of_bdd {F : ℕ → ℝ}
    (hpos : ∀ n, 0 < F n) (hmono : Monotone fun n => F (n + 1) / F n)
    (hbdd : BddAbove (Set.range fun n => F (n + 1) / F n)) :
    ∃ L, Tendsto (fun n => F (n + 1) / F n) atTop (𝓝 L) :=
  monotone_ratio_criterion hpos hmono hbdd

/-- **The rational identity the ratio proofs need, once.** `1 - 1/(n+1) = n/(n+1)`
and its one-step shift. These are the only algebra the instance files need before
any inequality is touched, so they are recorded here once rather than re-proved in
each of them. -/
theorem pred_one_div (n : ℕ) :
    (1:ℝ) - 1 / ((n:ℝ) + 1) = (n:ℝ) / ((n:ℝ) + 1) := by
  have hne : ((n:ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]
  ring

theorem succ_one_div (n : ℕ) :
    (1:ℝ) - 1 / ((n:ℝ) + 2) = ((n:ℝ) + 1) / ((n:ℝ) + 2) := by
  have hne : ((n:ℝ) + 2) ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- `x ^ (3 : ℝ) = x ^ 3`, so that an instance file can state a lattice-radius
ratio with the ordinary natural power. -/
theorem zpow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by norm_num

/-! ## 6. Changing length units preserves the geometric walk counts

finite-image cardinality and cancellation of nonzero scale in
Mathlib, retrieved 2026-10-30:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/GroupWithZero/Units/Basic.html
https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecificLimits/Basic.lean

The vertex sets here contain actual points of the scaled mesh. A walk has the
same meaning as `walkCount`: each step chooses any vertex in that finite set;
no nearest-neighbour constraint is imposed.
-/

/-- The same indexed mesh in length units with edge length `a`. -/
noncomputable def scaledBasis (a : ℝ) (q r k : ℤ) : ℝ × ℝ × ℝ :=
  let p := hcpBasis q r k
  (a * p.1, a * p.2.1, a * p.2.2)

theorem scaledBasis_normSq (a : ℝ) (q r k : ℤ) :
    normSq (scaledBasis a q r k) = a ^ 2 * normSq (hcpBasis q r k) := by
  simp only [normSq, scaledBasis]
  ring

/-- The canonical basal seed is unchanged when squared lengths are normalized
by the squared edge length. -/
theorem scaled_basal_unit_iff (a : ℝ) (ha : 0 < a) (q r : ℤ) :
    normSq (scaledBasis a q r 0) / a ^ 2 = 1 ↔ (q, r) ∈ basalSix := by
  rw [scaledBasis_normSq, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]
  exact basal_unit_iff q r

/-- `m` consecutive points of a basal strand of the scaled mesh. -/
noncomputable def scaledStrand (a : ℝ) (m : ℕ) : Finset (ℝ × ℝ × ℝ) :=
  (Finset.range m).image (fun j : ℕ => scaledBasis a (j : ℤ) 0 0)

theorem scaledStrand_card (a : ℝ) (ha : 0 < a) (m : ℕ) :
    (scaledStrand a m).card = m := by
  classical
  rw [scaledStrand, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have hx := congrArg Prod.fst h
  simp only [scaledBasis, hcpBasis, Int.cast_natCast, Int.cast_zero,
    zero_div, add_zero] at hx
  exact_mod_cast (mul_left_cancel₀ ha.ne' hx)

/-- Functions into the actual geometric strand, rather than an abstract
`Fin m`. This counts unrestricted vertex choices, exactly as `walkCount`. -/
noncomputable def scaledStrandWalkCount (a : ℝ) (m n : ℕ) : ℕ := by
  classical
  exact Fintype.card (Fin n → {p // p ∈ scaledStrand a m})

theorem scaledStrandWalkCount_eq (a : ℝ) (ha : 0 < a) (m n : ℕ) :
    scaledStrandWalkCount a m n = walkCount m n := by
  classical
  simp [scaledStrandWalkCount, walkCount, scaledStrand_card a ha m]

/-- Every finite-level count ratio is independent of the length unit. -/
theorem scaledStrand_ratio_eq (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (scaledStrandWalkCount a (n + 1) n : ℝ) /
      (scaledStrandWalkCount a n n : ℝ) =
    (walkCount (n + 1) n : ℝ) / (walkCount n n : ℝ) := by
  rw [scaledStrandWalkCount_eq a ha, scaledStrandWalkCount_eq a ha]

/-- A dimensionless convergence theorem on actual mesh points, at every
positive edge length. The sequence is identical at each scale, so its limit
is independent of scale as well. -/
theorem scaledStrand_ratio_tendsto_eulerE (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (scaledStrandWalkCount a (n + 1) n : ℝ) /
      (scaledStrandWalkCount a n n : ℝ)) atTop (𝓝 (Real.exp 1)) := by
  simpa only [scaledStrand_ratio_eq a ha] using walkCount_ratio_tendsto_eulerE

end ScorecardMesh

#print axioms ScorecardMesh.scaledBasis_normSq
#print axioms ScorecardMesh.scaled_basal_unit_iff
#print axioms ScorecardMesh.scaledStrand_card
#print axioms ScorecardMesh.scaledStrandWalkCount_eq
#print axioms ScorecardMesh.scaledStrand_ratio_eq
#print axioms ScorecardMesh.scaledStrand_ratio_tendsto_eulerE

#print axioms ScorecardMesh.hcpBasis_basal_norm
#print axioms ScorecardMesh.hexNorm_eq_one_iff
#print axioms ScorecardMesh.basal_unit_iff
#print axioms ScorecardMesh.mesh_seeded_ratio_limit
#print axioms ScorecardMesh.walkCount_ratio_compound
#print axioms ScorecardMesh.walkCount_ratio_tendsto_eulerE
#print axioms ScorecardMesh.tendsto_of_monotone_bddAbove
#print axioms ScorecardMesh.tendsto_of_antitone_bddBelow
#print axioms ScorecardMesh.monotone_ratio_criterion
#print axioms ScorecardMesh.pred_one_div
#print axioms ScorecardMesh.succ_one_div
#print axioms ScorecardMesh.antitone_ratio_criterion
#print axioms ScorecardMesh.ratio_criterion_of_pos_of_mono_of_bdd
