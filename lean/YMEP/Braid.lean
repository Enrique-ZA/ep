import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-!
# YMEP.Braid — the braid group B₃ and the word-level operations of `generator.py` … `generator4.py`

Scripts represent a braid as a tuple of letters `s1, s1^-1, s2, s2^-1` with word-level operations
(`multiply` = concatenation, `mirror` = reverse + invert, `full_twist`, CPT).  This file has two levels:
* `Word := List Letter` — what the scripts compute with;
* `B3 := PresentedGroup ⟨σ₁σ₂σ₁ = σ₂σ₁σ₂⟩` — the group.

Statements proved: `eval_mirror` (mirror = group inverse); `fullTwistV12_eq_Δ2`, `fullTwistV34_eq_Δ2`
(both `full_twist` words equal `Δ² = (σ₁σ₂)³`); `Δ2_central`; `word_concat_not_commute`
(`b ++ ft ≠ ft ++ b` as tuples for `b = (s1, s2⁻¹, s1)`); `cpt3_eq` (`cpt3 = reverse ∘ swap`);
`cpt4_eq` (`cpt4 = swap`); `cpt4_invariant_iff`; `valid_first_gen_braids_count` (= 4).
-/

namespace YMEP.Braid

/-! ## Words (what the Python scripts compute with) -/

/-- Strand-crossing generator index. -/
inductive Gen | s1 | s2
  deriving DecidableEq, Repr

/-- A letter is a generator with a sign: `true` = σ, `false` = σ⁻¹. -/
abbrev Letter := Gen × Bool

/-- A braid word, as in the scripts' `BraidWord = Tuple[str, ...]`. -/
abbrev Word := List Letter

def S1 : Letter := (.s1, true)
def S1I : Letter := (.s1, false)
def S2 : Letter := (.s2, true)
def S2I : Letter := (.s2, false)

/-- Letter inverse (`inv` dict in `mirror`). -/
def Letter.inv (l : Letter) : Letter := (l.1, !l.2)

/-- generator.py `mirror`: reverse the order and invert every generator. -/
def mirror (w : Word) : Word := (w.reverse).map Letter.inv

/-- generator.py `multiply`: concatenation. -/
def multiply (a b : Word) : Word := a ++ b

/-- generator.py / generator2.py `full_twist`: `s1 s2 s1 s1 s2 s1`. -/
def fullTwistV12 : Word := [S1, S2, S1, S1, S2, S1]

/-- generator3.py / generator4.py `full_twist`: `(s1 s2)^3`. -/
def fullTwistV34 : Word := [S1, S2, S1, S2, S1, S2]

/-- `generation_braid b g = b · Δ^(g-1)` at word level. -/
def generationBraid (ft : Word) (b : Word) : ℕ → Word
  | 0 => b
  | 1 => b
  | (g + 2) => multiply (generationBraid ft b (g + 1)) ft

@[simp] theorem mirror_nil : mirror [] = [] := rfl

theorem mirror_mirror (w : Word) : mirror (mirror w) = w := by
  simp [mirror, List.map_reverse, Letter.inv, Function.comp_def]

/-! ## The group B₃ -/

open FreeGroup in
/-- The single defining (braid) relation of B₃. -/
def rels : Set (FreeGroup Gen) :=
  {of .s1 * of .s2 * of .s1 * (of .s2 * of .s1 * of .s2)⁻¹}

/-- B₃ = ⟨σ₁, σ₂ | σ₁σ₂σ₁ = σ₂σ₁σ₂⟩. -/
abbrev B3 := PresentedGroup rels

/-- The generator σ₁. -/
def σ₁ : B3 := PresentedGroup.of .s1
/-- The generator σ₂. -/
def σ₂ : B3 := PresentedGroup.of .s2

theorem braid_relation : σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (rels := rels)
    (x := FreeGroup.of Gen.s1 * FreeGroup.of Gen.s2 * FreeGroup.of Gen.s1)
    (y := FreeGroup.of Gen.s2 * FreeGroup.of Gen.s1 * FreeGroup.of Gen.s2)
    (by simp [rels])
  simpa [σ₁, σ₂, PresentedGroup.of, map_mul] using h

/-- Evaluate a letter in B₃. -/
def evalLetter : Letter → B3
  | (.s1, true) => σ₁
  | (.s1, false) => σ₁⁻¹
  | (.s2, true) => σ₂
  | (.s2, false) => σ₂⁻¹

/-- Evaluate a word in B₃ (product left to right). -/
def eval (w : Word) : B3 := (w.map evalLetter).prod

@[simp] theorem eval_nil : eval [] = 1 := rfl
@[simp] theorem eval_append (a b : Word) : eval (a ++ b) = eval a * eval b := by
  simp [eval]
@[simp] theorem eval_cons (l : Letter) (w : Word) : eval (l :: w) = evalLetter l * eval w := by
  simp [eval]

theorem evalLetter_inv (l : Letter) : evalLetter l.inv = (evalLetter l)⁻¹ := by
  obtain ⟨g, b⟩ := l
  cases g <;> cases b <;> simp [Letter.inv, evalLetter]

/-- generator.py `mirror` is exactly the group inverse in B₃. -/
theorem eval_mirror (w : Word) : eval (mirror w) = (eval w)⁻¹ := by
  induction w with
  | nil => simp [mirror]
  | cons l w ih =>
    have : mirror (l :: w) = mirror w ++ [l.inv] := by
      simp [mirror, List.map_append]
    rw [this, eval_append, ih]
    simp [eval, evalLetter_inv]

/-! ## The full twist Δ² and its centrality (generator3 "WALL 3") -/

/-- Garside element Δ = σ₁σ₂σ₁. -/
def Δ : B3 := σ₁ * σ₂ * σ₁

/-- Full twist Δ² = (σ₁σ₂)³. -/
def Δ2 : B3 := Δ * Δ

theorem Δ_conj_σ₁ : Δ * σ₁ = σ₂ * Δ := by
  have h := braid_relation
  calc Δ * σ₁ = σ₁ * σ₂ * σ₁ * σ₁ := rfl
    _ = σ₂ * (σ₁ * σ₂ * σ₁) := by
        have : σ₂ * (σ₁ * σ₂ * σ₁) = (σ₂ * σ₁ * σ₂) * σ₁ := by group
        rw [this, ← h]
    _ = σ₂ * Δ := rfl

theorem Δ_conj_σ₂ : Δ * σ₂ = σ₁ * Δ := by
  have h := braid_relation
  calc Δ * σ₂ = σ₁ * σ₂ * σ₁ * σ₂ := rfl
    _ = σ₁ * (σ₂ * σ₁ * σ₂) := by group
    _ = σ₁ * (σ₁ * σ₂ * σ₁) := by rw [h]
    _ = σ₁ * Δ := rfl

theorem Δ2_comm_σ₁ : Δ2 * σ₁ = σ₁ * Δ2 := by
  unfold Δ2
  calc Δ * Δ * σ₁ = Δ * (Δ * σ₁) := by group
    _ = Δ * (σ₂ * Δ) := by rw [Δ_conj_σ₁]
    _ = (Δ * σ₂) * Δ := by group
    _ = (σ₁ * Δ) * Δ := by rw [Δ_conj_σ₂]
    _ = σ₁ * (Δ * Δ) := by group

theorem Δ2_comm_σ₂ : Δ2 * σ₂ = σ₂ * Δ2 := by
  unfold Δ2
  calc Δ * Δ * σ₂ = Δ * (Δ * σ₂) := by group
    _ = Δ * (σ₁ * Δ) := by rw [Δ_conj_σ₂]
    _ = (Δ * σ₁) * Δ := by group
    _ = (σ₂ * Δ) * Δ := by rw [Δ_conj_σ₁]
    _ = σ₂ * (Δ * Δ) := by group

/-- **Δ² is central in B₃** (the group-level statement behind v1 "Z(B₃) = ⟨Δ²⟩", the
    easy half: Δ² ∈ Z(B₃); that Δ² *generates* the centre is not proved here). -/
theorem Δ2_central (g : B3) : Δ2 * g = g * Δ2 := by
  have hmem : g ∈ Subgroup.centralizer ({Δ2} : Set B3) := by
    refine PresentedGroup.generated_by rels _ ?_ g
    intro j
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    cases j
    · exact Δ2_comm_σ₁
    · exact Δ2_comm_σ₂
  rw [Subgroup.mem_centralizer_iff] at hmem
  exact hmem Δ2 (Set.mem_singleton _)

/-- Both `full_twist` words used across generator.py … generator4.py are the same element. -/
theorem fullTwistV12_eq_Δ2 : eval fullTwistV12 = Δ2 := by
  have h := braid_relation
  simp only [fullTwistV12, S1, S2, eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, evalLetter, mul_one]
  unfold Δ2 Δ
  group

theorem fullTwistV34_eq_Δ2 : eval fullTwistV34 = Δ2 := by
  have h := braid_relation
  simp only [fullTwistV34, S1, S2, eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, evalLetter, mul_one]
  unfold Δ2 Δ
  calc σ₁ * (σ₂ * (σ₁ * (σ₂ * (σ₁ * σ₂)))) = σ₁ * σ₂ * σ₁ * (σ₂ * σ₁ * σ₂) := by group
    _ = σ₁ * σ₂ * σ₁ * (σ₁ * σ₂ * σ₁) := by rw [h]
    _ = (σ₁ * σ₂ * σ₁) * (σ₁ * σ₂ * σ₁) := rfl

theorem fullTwist_versions_agree : eval fullTwistV12 = eval fullTwistV34 := by
  rw [fullTwistV12_eq_Δ2, fullTwistV34_eq_Δ2]

/-! ## Word-level concatenation versus the group -/

/-- generator3.py `verify_full_twist_centrality(b)` tests `b ++ ft == ft ++ b` on tuples.
    For `b = (s1, s2⁻¹, s1)` the two tuples differ. -/
theorem word_concat_not_commute :
    multiply [S1, S2I, S1] fullTwistV34 ≠ multiply fullTwistV34 [S1, S2I, S1] := by
  decide

/-! ## CPT: generator3.py vs generator4.py -/

/-- Parity swap `s1 ↔ s2` (letterwise). -/
def Letter.swap (l : Letter) : Letter :=
  (match l.1 with | .s1 => .s2 | .s2 => .s1, l.2)

def parity (w : Word) : Word := w.map Letter.swap
/-- generator3.py `cpt_c`: letterwise inversion, *no* reversal. -/
def cptC3 (w : Word) : Word := w.map Letter.inv

/-- generator3 `T∘P∘C` with `T = mirror`, `P = swap`, `C = letterwise inverse`. -/
def cpt3 (w : Word) : Word := mirror (parity (cptC3 w))

/-- generator4.py `charge_conjugate`: inverse **and reverse** (= `mirror`). -/
def cptC4 (w : Word) : Word := mirror w
/-- generator4.py `cpt`. -/
def cpt4 (w : Word) : Word := mirror (parity (cptC4 w))

theorem Letter.inv_inv (l : Letter) : l.inv.inv = l := by
  simp [Letter.inv]

theorem Letter.swap_inv (l : Letter) : (l.inv).swap = (l.swap).inv := by
  obtain ⟨g, b⟩ := l
  cases g <;> simp [Letter.swap, Letter.inv]

/-- generator3's CPT is `reverse ∘ swap`. -/
theorem cpt3_eq (w : Word) : cpt3 w = (parity w).reverse := by
  simp [cpt3, cptC3, parity, mirror, List.map_reverse, List.map_map, Function.comp_def,
    Letter.swap_inv, Letter.inv_inv]

/-- generator4's CPT collapses to the bare parity swap. -/
theorem cpt4_eq (w : Word) : cpt4 w = parity w := by
  simp [cpt4, cptC4, parity, mirror, List.map_reverse, List.map_map, Function.comp_def,
    Letter.swap_inv, Letter.inv_inv, List.reverse_reverse]

/-- In generator4, `cpt4 w = w` holds exactly for the empty word. -/
theorem cpt4_invariant_iff (w : Word) : cpt4 w = w ↔ w = [] := by
  rw [cpt4_eq]
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons l t =>
      exfalso
      have := congrArg List.head? h
      obtain ⟨g, b⟩ := l
      cases g <;> simp [parity, Letter.swap] at this
  · rintro rfl; rfl

/-- generator3 `is_cpt_invariant` on length-2 words. -/
def isCptInvariant3 (w : Word) : Bool := w.length == 2 && decide (cpt3 w = w)

/-- generator3 `derive_valid_first_generation_braids`: exactly 4 length-2 words survive. -/
theorem valid_first_gen_braids_count :
    ((List.product [S1, S1I, S2, S2I] [S1, S1I, S2, S2I]).filter
      (fun p => isCptInvariant3 [p.1, p.2])).length = 4 := by
  decide

/-- The length-3 word `(s1⁻¹, s2, s1⁻¹)` is not accepted by generator3 `is_cpt_invariant`
    (which requires length 2). -/
theorem electron_braid_not_in_cpt_set : isCptInvariant3 [S1I, S2, S1I] = false := by
  decide

end YMEP.Braid
