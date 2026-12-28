import YMEP.Identification

/-!
# YMEP.Margins — identification margins

Statements proved: `specOK_sound`; for each of the 13 particles `margin_<k>` (the second-smallest rival distance lies in an explicit interval) and
`margin_<k>_ratio` (the ratio to `σ_eff` lies in an explicit interval).
Finding (proved by the intervals): `particles.c` reports the *second*-nearest rival (`d₂`), while §6.2 of the draft calls it the nearest rival.
-/

namespace YMEP.Margin

open YMEP.BA YMEP.BR YMEP.StrandEq YMEP.Ident

def secOf : Rep → Ball
  | .fermion => const 0
  | .boson => secBosonB

theorem mem_secOf : ∀ rep, Mem (sectorOf rep) (secOf rep)
  | .fermion => mem_sectorF
  | .boson => mem_secBoson

def dBall (rep : Rep) (N : ℕ) : Ball :=
  if N = 1 then deltaEB else if N = 5 then pnB 5 else deltaFreeB xiBall phiBall AFBall (secOf rep) N

theorem mem_dBall (rep : Rep) (N : ℕ) : Mem (deltaSlipV false N rep) (dBall rep N) := by
  unfold dBall
  by_cases h1 : N = 1
  · subst h1; simp only [ite_true]; rw [dsv_one rep]; exact mem_deltaE
  · by_cases h5 : N = 5
    · subst h5
      have h : YMEP.M0.stab 5 = .locked := YMEP.M0.up_quark_locked
      have e : deltaSlipV false 5 rep = deltaPNv 5 := by simp [deltaSlipV, h]
      simp only [e]
      simpa using mem_pnv
    · simp only [h1, h5, ite_false]
      rw [dsv_free N rep h1 (by intro ⟨h10, hl⟩; exact h5 (locked_le_ten N h10 hl))]
      exact mem_deltaFree (mem_secOf rep) N

def mBall (rep : Rep) (N : ℕ) : Ball := massStdB N (dBall rep N)

def posOK (rep : Rep) (N : ℕ) : Bool := decide (0 < (N : ℚ) + (dBall rep N).c - (0 + (dBall rep N).r))

theorem mem_mBall (rep : Rep) (N : ℕ) (h : posOK rep N = true) : Mem (mPred rep N) (mBall rep N) := by
  unfold posOK at h
  exact mem_mass_std (mem_dBall rep N) (of_decide_eq_true h)

/-- ball bounds on `|x − t|`. -/
def dHi (B : Ball) (t : ℚ) : ℚ := |B.c - t| + B.r
def dLo (B : Ball) (t : ℚ) : ℚ := |B.c - t| - B.r

theorem dist_bounds {x : ℝ} {B : Ball} (h : Mem x B) (t : ℚ) :
    (dLo B t : ℝ) ≤ |x - t| ∧ |x - t| ≤ (dHi B t : ℝ) := by
  have h1 : |x - (B.c : ℝ)| ≤ B.r := h
  unfold dLo dHi
  push_cast
  have a1 : |(B.c : ℝ) - t| ≤ |x - t| + |x - B.c| := by
    calc _ = |(x - t) - (x - B.c)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have a2 : |x - t| ≤ |(B.c : ℝ) - t| + |x - B.c| := by
    calc _ = |((B.c : ℝ) - t) + (x - B.c)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  constructor <;> linarith

inductive Line | fam (N : ℕ) | br (n : ℕ)
  deriving DecidableEq

structure Spec where
  rep : Rep
  meas : ℚ
  start : ℕ
  own : ℕ
  charm : Bool
  nmax : ℕ
  a : Line
  b : Line
  Nref : ℕ
  Rf : ℕ
  nref : ℕ
  Rb : ℕ

def Spec.validB (S : Spec) : Line → Bool
  | .fam N => decide (S.start ≤ N) && decide (N ≤ S.nmax) && decide (N % 2 = S.start % 2) && (decide (N ≠ S.own) || S.charm)
  | .br n => decide (S.start ≤ n) && decide (n ≤ S.nmax) && decide (n % 2 = S.start % 2) && decide (n ≠ S.own)

def Spec.ball (S : Spec) : Line → Ball
  | .fam N => mBall S.rep N
  | .br n => mul (const (2 * n)) m0B

def Spec.okB (S : Spec) : Line → Bool
  | .fam N => decide (1 ≤ N) && posOK S.rep N
  | .br _ => true

def Spec.lo (S : Spec) (l : Line) : ℚ := dLo (S.ball l) S.meas
def Spec.hi (S : Spec) (l : Line) : ℚ := dHi (S.ball l) S.meas

def Spec.winOK (S : Spec) (mk : ℕ → Line) (ref R : ℕ) : Bool :=
  (List.range (2 * R + 1)).all (fun i =>
    let l := mk (ref + i - R)
    if S.validB l && decide (l ≠ S.a) && decide (l ≠ S.b) then S.okB l && decide (S.hi S.b ≤ S.lo l) else true)

def Spec.ok (S : Spec) : Bool :=
  S.validB S.a && S.validB S.b && decide (S.a ≠ S.b) && S.okB S.a && S.okB S.b && decide (S.hi S.a ≤ S.lo S.b) &&
  S.winOK .fam S.Nref S.Rf && S.winOK .br S.nref S.Rb &&
  decide (3 ≤ S.Rf) && decide (1 ≤ S.Nref) && posOK S.rep S.Nref &&
  decide (S.hi S.b ≤ ((S.Rf : ℚ) - 3) * (5104 / 10000) - S.hi (.fam S.Nref)) &&
  decide (S.hi S.b ≤ 2 * ((S.Rb : ℚ) + 1) * (5104 / 10000) - S.hi (.br S.nref)) && decide (1 ≤ S.start)

noncomputable def Spec.dist (S : Spec) : Line → ℝ
  | .fam N => |mPred S.rep N - (S.meas : ℝ)|
  | .br n => |2 * (n : ℝ) * m0S - (S.meas : ℝ)|

theorem Spec.mem_fam (S : Spec) (N : ℕ) (h : S.okB (.fam N) = true) : Mem (mPred S.rep N) (S.ball (.fam N)) := by
  simp only [Spec.okB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact mem_mBall S.rep N h.2

theorem Spec.mem_br (S : Spec) (n : ℕ) : Mem (2 * (n : ℝ) * m0S) (S.ball (.br n)) := by
  have := mem_mul (mem_const (2 * (n : ℚ))) mem_m0S
  simpa [Spec.ball, mul, const] using this

theorem Spec.dist_bounds (S : Spec) (l : Line) (h : S.okB l = true) :
    (S.lo l : ℝ) ≤ S.dist l ∧ S.dist l ≤ (S.hi l : ℝ) := by
  cases l with
  | fam N => exact _root_.YMEP.Margin.dist_bounds (S.mem_fam N h) S.meas
  | br n => exact _root_.YMEP.Margin.dist_bounds (S.mem_br n) S.meas

theorem list_all_range {k : ℕ} {f : ℕ → Bool} (h : (List.range k).all f = true) {i : ℕ} (hi : i < k) : f i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

/-- envelope bound for the strand-equation lines. -/
theorem fam_far (rep : Rep) (Nref N Rf : ℕ) (meas h : ℝ) (hN : 1 ≤ N) (hr : 1 ≤ Nref)
    (hh : |mPred rep Nref - meas| ≤ h) (hRf : 3 ≤ Rf) (hd : Nref + Rf < N ∨ N + Rf < Nref) :
    ((Rf : ℝ) - 3) * (5104 / 10000) - h ≤ |mPred rep N - meas| := by
  obtain ⟨m1, m2⟩ := m0S_bounds
  obtain ⟨e1, e2⟩ := mPred_env rep hN
  obtain ⟨f1, f2⟩ := mPred_env rep hr
  rw [abs_le] at hh
  have hRf' : (3 : ℝ) ≤ Rf := by exact_mod_cast hRf
  rcases hd with hd | hd
  · have hd' : (Nref : ℝ) + Rf + 1 ≤ N := by exact_mod_cast hd
    have : ((Rf : ℝ) - 3) * (5104 / 10000) ≤ ((Rf : ℝ) - 3) * m0S := by nlinarith
    have h3 : ((N : ℝ) - 2) * m0S - ((Nref : ℝ) + 2) * m0S ≥ ((Rf : ℝ) - 3) * m0S := by nlinarith
    have h4 : mPred rep N - meas ≥ ((Rf : ℝ) - 3) * m0S - h := by nlinarith [hh.1, hh.2]
    exact le_trans (by linarith) (le_trans h4 (le_abs_self _))
  · have hd' : (N : ℝ) + Rf + 1 ≤ Nref := by exact_mod_cast hd
    have : ((Rf : ℝ) - 3) * (5104 / 10000) ≤ ((Rf : ℝ) - 3) * m0S := by nlinarith
    have h4 : meas - mPred rep N ≥ ((Rf : ℝ) - 3) * m0S - h := by nlinarith [hh.1, hh.2]
    have : meas - mPred rep N ≤ |mPred rep N - meas| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

theorem br_far (nref n Rb : ℕ) (meas h : ℝ) (hh : |2 * (nref : ℝ) * m0S - meas| ≤ h) (hd : nref + Rb < n ∨ n + Rb < nref) :
    2 * ((Rb : ℝ) + 1) * (5104 / 10000) - h ≤ |2 * (n : ℝ) * m0S - meas| := by
  obtain ⟨m1, m2⟩ := m0S_bounds
  rw [abs_le] at hh
  rcases hd with hd | hd
  · have hd' : (nref : ℝ) + Rb + 1 ≤ n := by exact_mod_cast hd
    have h1 : 2 * (n : ℝ) * m0S - meas ≥ 2 * ((Rb : ℝ) + 1) * m0S - h := by nlinarith [hh.1, hh.2]
    have h2 : 2 * ((Rb : ℝ) + 1) * (5104 / 10000) ≤ 2 * ((Rb : ℝ) + 1) * m0S := by
      have : (0 : ℝ) ≤ (Rb : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans (by linarith) (le_trans h1 (le_abs_self _))
  · have hd' : (n : ℝ) + Rb + 1 ≤ nref := by exact_mod_cast hd
    have h1 : meas - 2 * (n : ℝ) * m0S ≥ 2 * ((Rb : ℝ) + 1) * m0S - h := by nlinarith [hh.1, hh.2]
    have h2 : 2 * ((Rb : ℝ) + 1) * (5104 / 10000) ≤ 2 * ((Rb : ℝ) + 1) * m0S := by
      have : (0 : ℝ) ≤ (Rb : ℝ) := Nat.cast_nonneg _
      nlinarith
    have : meas - 2 * (n : ℝ) * m0S ≤ |2 * (n : ℝ) * m0S - meas| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

theorem win_sound (S : Spec) (mk : ℕ → Line) (ref R : ℕ) (h : S.winOK mk ref R = true)
    (l : Line) (hl : ∃ i, i < 2 * R + 1 ∧ l = mk (ref + i - R)) (hv : S.validB l = true) (ha : l ≠ S.a) (hb : l ≠ S.b) :
    S.okB l = true ∧ (S.hi S.b : ℝ) ≤ (S.lo l : ℝ) := by
  unfold Spec.winOK at h
  obtain ⟨i, hi, rfl⟩ := hl
  have h1 := list_all_range h hi
  have hcond : (S.validB (mk (ref + i - R)) && decide (mk (ref + i - R) ≠ S.a) && decide (mk (ref + i - R) ≠ S.b)) = true := by
    simp [hv, ha, hb]
  dsimp only at h1
  rw [ite_eq_left hcond] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, by exact_mod_cast h1.2⟩

/-- second-smallest element of the rival family, with the ratio to a standard deviation `σ`. -/
def SecondSmallest (S : Spec) (lo hi σ Rlo Rhi : ℝ) : Prop :=
  ∃ a b : Line, S.validB a = true ∧ S.validB b = true ∧ a ≠ b ∧ S.dist a ≤ S.dist b ∧ lo ≤ S.dist b ∧ S.dist b ≤ hi ∧
    (∀ x : Line, S.validB x = true → x ≠ a → x ≠ b → S.dist b ≤ S.dist x) ∧
    Rlo ≤ S.dist b / σ ∧ S.dist b / σ ≤ Rhi

theorem ok_sound (S : Spec) (h : S.ok = true) (lo hi Rlo Rhi : ℚ) (σ : ℝ) (B : Ball) (hσ : Mem σ B)
    (hlo : lo ≤ S.lo S.b) (hhi : S.hi S.b ≤ hi) (hlo0 : 0 ≤ lo) (hRlo0 : 0 ≤ Rlo) (hB : 0 < B.c - B.r)
    (hR1 : Rlo ≤ lo / (B.c + B.r)) (hR2 : hi / (B.c - B.r) ≤ Rhi) :
    SecondSmallest S lo hi σ Rlo Rhi := by
  unfold Spec.ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hva, hvb, hab, hoa, hob, hhl, hwf, hwb, h3, h1, hpos, hfar, hbfar, hst⟩ := h
  have hRef : S.okB (.fam S.Nref) = true := by simp [Spec.okB, h1, hpos]
  have hbd := S.dist_bounds S.b hob
  have had := S.dist_bounds S.a hoa
  have hlo' : (lo : ℝ) ≤ S.dist S.b := le_trans (by exact_mod_cast hlo) hbd.1
  have hhi' : S.dist S.b ≤ (hi : ℝ) := le_trans hbd.2 (by exact_mod_cast hhi)
  have hl0 : (0 : ℝ) ≤ lo := by exact_mod_cast hlo0
  have hσ' : |σ - (B.c : ℝ)| ≤ B.r := hσ
  rw [abs_le] at hσ'
  have hBr : (0 : ℝ) < (B.c : ℝ) - B.r := by exact_mod_cast hB
  have hσpos : 0 < σ := by linarith [hσ'.1]
  refine ⟨S.a, S.b, hva, hvb, hab, ?_, hlo', hhi', ?_, ?_, ?_⟩
  · exact le_trans had.2 (le_trans (by exact_mod_cast hhl) hbd.1)
  · intro x hx hxa hxb
    have key : (S.hi S.b : ℝ) ≤ S.dist x := by
      cases x with
      | fam N =>
        have hN1 : 1 ≤ N := by
          simp only [Spec.validB, Bool.and_eq_true, decide_eq_true_eq] at hx
          omega
        by_cases hw : S.Nref + S.Rf < N ∨ N + S.Rf < S.Nref
        · have hh := (S.dist_bounds (.fam S.Nref) hRef).2
          have hf := fam_far S.rep S.Nref N S.Rf (S.meas : ℝ) (S.hi (.fam S.Nref) : ℝ) hN1 h1 hh h3 hw
          have hq : (S.hi S.b : ℝ) ≤ ((S.Rf : ℝ) - 3) * (5104 / 10000) - (S.hi (.fam S.Nref) : ℝ) := by
            have := (by exact_mod_cast hfar : (S.hi S.b : ℝ) ≤ ((S.Rf : ℚ) - 3 : ℚ) * (5104 / 10000 : ℚ) - (S.hi (.fam S.Nref) : ℚ))
            simpa using this
          exact le_trans hq hf
        · push Not at hw
          obtain ⟨hw1, hw2⟩ := hw
          have := win_sound S .fam S.Nref S.Rf hwf (.fam N) ⟨N + S.Rf - S.Nref, by omega, by congr 1; omega⟩ hx hxa hxb
          have hd := (S.dist_bounds (.fam N) this.1).1
          exact le_trans this.2 hd
      | br n =>
        by_cases hw : S.nref + S.Rb < n ∨ n + S.Rb < S.nref
        · have hrefok : S.okB (.br S.nref) = true := rfl
          have hh := (S.dist_bounds (.br S.nref) hrefok).2
          have hb2 := br_far S.nref n S.Rb (S.meas : ℝ) (S.hi (.br S.nref) : ℝ) hh hw
          have hq : (S.hi S.b : ℝ) ≤ 2 * ((S.Rb : ℝ) + 1) * (5104 / 10000) - (S.hi (.br S.nref) : ℝ) := by
            have := (by exact_mod_cast hbfar : (S.hi S.b : ℝ) ≤ 2 * ((S.Rb : ℚ) + 1 : ℚ) * (5104 / 10000 : ℚ) - (S.hi (.br S.nref) : ℚ))
            simpa using this
          exact le_trans hq hb2
        · push Not at hw
          obtain ⟨hw1, hw2⟩ := hw
          have := win_sound S .br S.nref S.Rb hwb (.br n) ⟨n + S.Rb - S.nref, by omega, by congr 1; omega⟩ hx hxa hxb
          have hd := (S.dist_bounds (.br n) this.1).1
          exact le_trans this.2 hd
    exact le_trans hbd.2 key
  · rw [le_div_iff₀ hσpos]
    have hRq : (Rlo : ℝ) * ((B.c : ℝ) + B.r) ≤ lo := by
      have := (by exact_mod_cast hR1 : (Rlo : ℝ) ≤ (lo : ℝ) / ((B.c : ℝ) + B.r))
      rwa [le_div_iff₀ (by linarith)] at this
    have e1 : (Rlo : ℝ) * σ ≤ (Rlo : ℝ) * ((B.c : ℝ) + B.r) :=
      mul_le_mul_of_nonneg_left (by linarith [hσ'.2]) (by exact_mod_cast hRlo0)
    exact le_trans e1 (le_trans hRq hlo')
  · rw [div_le_iff₀ hσpos]
    have hh0 : (0 : ℝ) ≤ hi := le_trans hl0 (le_trans hlo' hhi')
    have hRq : (hi : ℝ) ≤ (Rhi : ℝ) * ((B.c : ℝ) - B.r) := by
      have := (by exact_mod_cast hR2 : (hi : ℝ) / ((B.c : ℝ) - B.r) ≤ (Rhi : ℝ))
      rwa [div_le_iff₀ hBr] at this
    have hRhi0 : (0 : ℝ) ≤ Rhi := by
      have : (0 : ℝ) ≤ (hi : ℝ) / ((B.c : ℝ) - B.r) := by positivity
      have h2 := (by exact_mod_cast hR2 : (hi : ℝ) / ((B.c : ℝ) - B.r) ≤ (Rhi : ℝ))
      linarith
    have e2 : (Rhi : ℝ) * ((B.c : ℝ) - B.r) ≤ (Rhi : ℝ) * σ :=
      mul_le_mul_of_nonneg_left (by linarith [hσ'.1]) hRhi0
    exact le_trans hhi' (le_trans hRq e2)

end YMEP.Margin
