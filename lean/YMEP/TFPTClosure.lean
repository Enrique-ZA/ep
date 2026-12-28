import YMEP.BallArith
import YMEP.AlphaParams

/-!
# YMEP.TFPTClosure — the EM closure equation of Topological Fixed-Point Theory, derived in Lean

Statements proved: `F_zero_of_G_zero`, `G_lo_neg`, `G_hi_pos`, `exists_root`, `root_close_to_input`.
Not proved here: uniqueness of the positive root (claimed in the cited paper, Lemma 1); the derivation of the constants `c₃`, `φ_base`, `δ_top`, `b₁` from the E8 compiler.
-/

namespace YMEP.TFPT

open Real YMEP.BA

noncomputable def c3 : ℝ := 1 / (8 * π)
noncomputable def phiBase : ℝ := 1 / (6 * π)
noncomputable def dtop : ℝ := 3 / (256 * π ^ 4)
noncomputable def b1 : ℝ := 41 / 10

noncomputable def qf (a : ℝ) : ℝ := dtop * Real.exp (-2 * a)
noncomputable def phiSeam (a : ℝ) : ℝ := phiBase + qf a * (1 - qf a) ^ (-(5 / 4) : ℝ)
noncomputable def rhs (a : ℝ) : ℝ := (a ^ 3 - 2 * c3 ^ 3 * a ^ 2) / (8 * b1 * c3 ^ 6)
noncomputable def F (a : ℝ) : ℝ := a ^ 3 - 2 * c3 ^ 3 * a ^ 2 - 8 * b1 * c3 ^ 6 * Real.log (1 / phiSeam a)
noncomputable def G (a : ℝ) : ℝ := phiSeam a - Real.exp (-(rhs a))

theorem c3_pos : 0 < c3 := by unfold c3; have := Real.pi_pos; positivity
theorem dtop_pos : 0 < dtop := by unfold dtop; have := Real.pi_pos; positivity

theorem dtop_lt : dtop < 1 / 100 := by
  unfold dtop
  have p := Real.pi_gt_three
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : (3 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ p (by norm_num) (by norm_num)
  nlinarith

theorem qf_lt {a : ℝ} (ha : 0 ≤ a) : qf a < 1 / 100 := by
  unfold qf
  have h1 : Real.exp (-2 * a) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have := dtop_lt
  have := dtop_pos
  nlinarith [Real.exp_pos (-2 * a)]

theorem qf_pos (a : ℝ) : 0 < qf a := mul_pos dtop_pos (Real.exp_pos _)

theorem phiSeam_pos {a : ℝ} (ha : 0 ≤ a) : 0 < phiSeam a := by
  unfold phiSeam
  have hq := qf_pos a
  have hq1 := qf_lt ha
  have : 0 < (1 - qf a) ^ (-(5 / 4) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < phiBase := by unfold phiBase; have := Real.pi_pos; positivity
  positivity

theorem F_zero_of_G_zero {a : ℝ} (ha : 0 ≤ a) (h : G a = 0) : F a = 0 := by
  unfold G at h
  have hp := phiSeam_pos ha
  have h1 : phiSeam a = Real.exp (-(rhs a)) := by linarith
  have h2 : Real.log (1 / phiSeam a) = rhs a := by
    rw [one_div, Real.log_inv, h1, Real.log_exp]; ring
  unfold F
  rw [h2]
  unfold rhs
  have hc : 8 * b1 * c3 ^ 6 ≠ 0 := by
    have := c3_pos
    unfold b1; positivity
  rw [mul_div_cancel₀ _ hc]
  ring

/-! ### Ball evaluation -/

def powSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => powSum x n + x ^ (n + 1) / ((n + 1 : ℕ) : ℚ)

theorem powSum_cast (x : ℚ) (n : ℕ) :
    ((powSum x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [powSum]

theorem powSum_mono {lo x : ℝ} (hlo : 0 ≤ lo) (h : lo ≤ x) (n : ℕ) :
    ∑ i ∈ Finset.range n, lo ^ (i + 1) / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1) := by
  apply Finset.sum_le_sum
  intro i _
  have : lo ^ (i + 1) ≤ x ^ (i + 1) := pow_le_pow_left₀ hlo h _
  have hp : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  exact div_le_div_of_nonneg_right this hp.le

/-- `−ln(1 − x)` between explicit rational bounds, for `0 ≤ lo ≤ x ≤ hi ≤ 1/2`. -/
theorem neglog_bounds {x : ℝ} {lo hi : ℚ} (hlo : (0 : ℝ) ≤ lo) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) (h3 : (hi : ℝ) ≤ 1 / 2) (n : ℕ) :
    ((powSum lo n : ℚ) : ℝ) - (hi : ℝ) ^ (n + 1) / (1 - hi) ≤ -Real.log (1 - x) ∧
    -Real.log (1 - x) ≤ ((powSum hi n : ℚ) : ℝ) + (hi : ℝ) ^ (n + 1) / (1 - hi) := by
  have hx0 : 0 ≤ x := le_trans hlo h1
  have hx1 : x < 1 := by linarith
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have key := Real.abs_log_sub_add_sum_range_le habs n
  rw [abs_of_nonneg hx0] at key
  have tail : x ^ (n + 1) / (1 - x) ≤ (hi : ℝ) ^ (n + 1) / (1 - hi) := by
    have hpow : x ^ (n + 1) ≤ (hi : ℝ) ^ (n + 1) := pow_le_pow_left₀ hx0 h2 _
    have hden : 0 < 1 - (hi : ℝ) := by linarith
    have hden2 : 1 - (hi : ℝ) ≤ 1 - x := by linarith
    have hhi0 : (0 : ℝ) ≤ hi := le_trans hx0 h2
    calc x ^ (n + 1) / (1 - x) ≤ (hi : ℝ) ^ (n + 1) / (1 - x) := div_le_div_of_nonneg_right hpow (by linarith)
      _ ≤ (hi : ℝ) ^ (n + 1) / (1 - hi) := by
          apply div_le_div_of_nonneg_left (pow_nonneg hhi0 _) hden hden2
  rw [abs_le] at key
  rw [powSum_cast, powSum_cast]
  have m1 := powSum_mono (by exact_mod_cast hlo) h1 n
  have m2 := powSum_mono hx0 h2 n
  constructor <;> linarith [key.1, key.2]


theorem mem_ofBounds_le {x : ℝ} {lo hi : ℚ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) : Mem x (ofBounds lo hi) := by
  unfold Mem ofBounds
  push_cast
  rw [abs_le]; constructor <;> linarith

def pi2B : Ball := mul piB piB
def pi3B : Ball := mul pi2B piB
def pi4B : Ball := mul pi2B pi2B

def c3B : Ball := inv (smul 8 piB)
def c33B : Ball := mul c3B (mul c3B c3B)
def phiBaseB : Ball := inv (smul 6 piB)
def dtopB : Ball := mul (const 3) (inv (smul 256 pi4B))

theorem mem_pi4 : Mem (π ^ 4) pi4B := by
  have h := mem_mul (mem_mul mem_pi mem_pi) (mem_mul mem_pi mem_pi)
  unfold pi4B pi2B
  convert h using 1; ring

theorem mem_c3 : Mem c3 c3B := by
  have h := mem_inv (mem_smul (8 : ℚ) mem_pi) (by decide +kernel)
  unfold c3 c3B
  convert h using 1; push_cast; ring

theorem mem_c33 : Mem (c3 ^ 3) c33B := by
  have h := mem_mul mem_c3 (mem_mul mem_c3 mem_c3)
  unfold c33B
  convert h using 1; ring

theorem mem_phiBase : Mem phiBase phiBaseB := by
  have h := mem_inv (mem_smul (6 : ℚ) mem_pi) (by decide +kernel)
  unfold phiBase phiBaseB
  convert h using 1; push_cast; ring

theorem mem_dtop : Mem dtop dtopB := by
  have h := mem_mul (mem_const 3) (mem_inv (mem_smul (256 : ℚ) mem_pi4) (by decide +kernel))
  unfold dtop dtopB
  convert h using 1; push_cast; ring

def qB (a : ℚ) : Ball := mul dtopB (expB (smul (-2) (const a)))

theorem mem_qf (a : ℚ) (hc : |(smul (-2) (const a)).c| + (smul (-2) (const a)).r ≤ 8) : Mem (qf a) (qB a) := by
  have hx := mem_smul (-2 : ℚ) (mem_const a)
  have h := mem_mul mem_dtop (mem_expB hx hc 14 (by norm_num))
  unfold qf qB
  convert h using 2; push_cast; ring

/-- `(1 − x)^{−5/4}` for `x` in the ball `Q` (`0 ≤ lo`, `hi ≤ 1/2`): `exp((5/4)(−ln(1−x)))` with `−ln(1−x)` bracketed by `neglog_bounds` (n = 4). -/
def tB (Q : Ball) : Ball :=
  expB (smul (5 / 4) (ofBounds (powSum (Q.c - Q.r) 4 - (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r)))
    (powSum (Q.c + Q.r) 4 + (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r)))))

theorem mem_t {x : ℝ} {Q : Ball} (hx : Mem x Q) (h0 : 0 ≤ Q.c - Q.r) (h1 : Q.c + Q.r ≤ 1 / 2)
    (hc : |(smul (5 / 4) (ofBounds (powSum (Q.c - Q.r) 4 - (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r)))
      (powSum (Q.c + Q.r) 4 + (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r))))).c| +
      (smul (5 / 4) (ofBounds (powSum (Q.c - Q.r) 4 - (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r)))
      (powSum (Q.c + Q.r) 4 + (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r))))).r ≤ 8) :
    Mem ((1 - x) ^ (-(5 / 4) : ℝ)) (tB Q) := by
  have hx' : |x - (Q.c : ℝ)| ≤ Q.r := hx
  rw [abs_le] at hx'
  have hr0 : (0 : ℝ) ≤ Q.r := Mem.r_nonneg hx
  have h0' : (0 : ℝ) ≤ ((Q.c - Q.r : ℚ) : ℝ) := by exact_mod_cast h0
  have h1' : ((Q.c + Q.r : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    simpa using this
  have hlo : ((Q.c - Q.r : ℚ) : ℝ) ≤ x := by push_cast; linarith
  have hhi : x ≤ ((Q.c + Q.r : ℚ) : ℝ) := by push_cast; linarith
  obtain ⟨b1', b2'⟩ := neglog_bounds h0' hlo hhi h1' 4
  have hx1 : 0 < 1 - x := by
    have : x ≤ 1 / 2 := le_trans hhi h1'
    linarith
  have hS : Mem (-Real.log (1 - x)) (ofBounds (powSum (Q.c - Q.r) 4 - (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r)))
      (powSum (Q.c + Q.r) 4 + (Q.c + Q.r) ^ 5 / (1 - (Q.c + Q.r)))) := by
    apply mem_ofBounds_le
    · push_cast at b1' ⊢; linarith
    · push_cast at b2' ⊢; linarith
  have h := mem_expB (mem_smul (5 / 4 : ℚ) hS) hc 14 (by norm_num)
  unfold tB
  have e : (1 - x) ^ (-(5 / 4) : ℝ) = Real.exp (((5 / 4 : ℚ) : ℝ) * -Real.log (1 - x)) := by
    rw [Real.rpow_def_of_pos hx1]
    congr 1; push_cast; ring
  rw [e]
  exact h

def phiSeamB (a : ℚ) : Ball := add phiBaseB (mul (qB a) (tB (qB a)))

theorem mem_phiSeam (a : ℚ) (hc : |(smul (-2) (const a)).c| + (smul (-2) (const a)).r ≤ 8)
    (h0 : 0 ≤ (qB a).c - (qB a).r) (h1 : (qB a).c + (qB a).r ≤ 1 / 2)
    (hc2 : |(smul (5 / 4) (ofBounds (powSum ((qB a).c - (qB a).r) 4 - ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r)))
      (powSum ((qB a).c + (qB a).r) 4 + ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r))))).c| +
      (smul (5 / 4) (ofBounds (powSum ((qB a).c - (qB a).r) 4 - ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r)))
      (powSum ((qB a).c + (qB a).r) 4 + ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r))))).r ≤ 8) :
    Mem (phiSeam a) (phiSeamB a) := by
  have hq := mem_qf a hc
  have ht := mem_t hq h0 h1 hc2
  unfold phiSeam phiSeamB
  exact mem_add mem_phiBase (mem_mul hq ht)


/-! ### `G` on balls, bracket, intermediate value theorem -/

def rhsB (a : ℚ) : Ball :=
  mul (sub (const (a ^ 3)) (mul (smul 2 c33B) (const (a ^ 2))))
    (inv (mul (const (8 * (41 / 10))) (mul c33B c33B)))

theorem mem_rhs (a : ℚ)
    (hd : (mul (const (8 * (41 / 10 : ℚ))) (mul c33B c33B)).r < |(mul (const (8 * (41 / 10 : ℚ))) (mul c33B c33B)).c|) :
    Mem (rhs a) (rhsB a) := by
  have hnum := mem_sub (mem_const (a ^ 3)) (mem_mul (mem_smul (2 : ℚ) mem_c33) (mem_const (a ^ 2)))
  have hden := mem_mul (mem_const (8 * (41 / 10 : ℚ))) (mem_mul mem_c33 mem_c33)
  have h := mem_mul hnum (mem_inv hden hd)
  unfold rhs rhsB b1
  convert h using 1; push_cast; ring

def GB (a : ℚ) : Ball := sub (phiSeamB a) (expB (neg (rhsB a)))

theorem mem_G (a : ℚ) (hc : |(smul (-2) (const a)).c| + (smul (-2) (const a)).r ≤ 8)
    (h0 : 0 ≤ (qB a).c - (qB a).r) (h1 : (qB a).c + (qB a).r ≤ 1 / 2)
    (hc2 : |(smul (5 / 4) (ofBounds (powSum ((qB a).c - (qB a).r) 4 - ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r)))
      (powSum ((qB a).c + (qB a).r) 4 + ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r))))).c| +
      (smul (5 / 4) (ofBounds (powSum ((qB a).c - (qB a).r) 4 - ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r)))
      (powSum ((qB a).c + (qB a).r) 4 + ((qB a).c + (qB a).r) ^ 5 / (1 - ((qB a).c + (qB a).r))))).r ≤ 8)
    (hd : (mul (const (8 * (41 / 10 : ℚ))) (mul c33B c33B)).r < |(mul (const (8 * (41 / 10 : ℚ))) (mul c33B c33B)).c|)
    (he : |(neg (rhsB a)).c| + (neg (rhsB a)).r ≤ 8) :
    Mem (G a) (GB a) := by
  have h := mem_sub (mem_phiSeam a hc h0 h1 hc2) (mem_expB (mem_neg (mem_rhs a hd)) he 14 (by norm_num))
  unfold G GB
  exact h

/-- the bracket for `α`: `1/137.03599925` and `1/137.03599915`. -/
def aLo : ℚ := 100000000 / 13703599925
def aHi : ℚ := 100000000 / 13703599915


theorem G_lo_neg : G aLo < 0 := by
  have h := mem_G aLo (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 : |G aLo - ((GB aLo).c : ℝ)| ≤ (GB aLo).r := h
  have hq : (GB aLo).c + (GB aLo).r < 0 := by decide +kernel
  have hq' : ((GB aLo).c : ℝ) + (GB aLo).r < 0 := by exact_mod_cast hq
  rw [abs_le] at h1
  linarith [h1.2]

theorem G_hi_pos : 0 < G aHi := by
  have h := mem_G aHi (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 : |G aHi - ((GB aHi).c : ℝ)| ≤ (GB aHi).r := h
  have hq : 0 < (GB aHi).c - (GB aHi).r := by decide +kernel
  have hq' : (0 : ℝ) < ((GB aHi).c : ℝ) - (GB aHi).r := by exact_mod_cast hq
  rw [abs_le] at h1
  linarith [h1.1]

theorem G_continuousOn : ContinuousOn G (Set.Ici 0) := by
  intro a ha
  have ha' : (0 : ℝ) ≤ a := ha
  apply ContinuousAt.continuousWithinAt
  have hq : ContinuousAt qf a := by
    unfold qf
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt
  have hbase : ContinuousAt (fun x => 1 - qf x) a := continuousAt_const.sub hq
  have hne : (1 - qf a) ≠ 0 := by have := qf_lt ha'; intro h; linarith
  have hr : ContinuousAt (fun x => (1 - qf x) ^ (-(5 / 4) : ℝ)) a := hbase.rpow_const (Or.inl hne)
  have hphi : ContinuousAt phiSeam a := by
    unfold phiSeam
    exact continuousAt_const.add (hq.mul hr)
  have hrhs : ContinuousAt rhs a := by
    unfold rhs
    exact ((continuous_pow 3).sub (continuous_const.mul (continuous_pow 2))).div_const _ |>.continuousAt
  unfold G
  exact hphi.sub (Real.continuous_exp.continuousAt.comp hrhs.neg)

theorem exists_root : ∃ a : ℝ, (aLo : ℝ) ≤ a ∧ a ≤ aHi ∧ G a = 0 := by
  have hle : (aLo : ℝ) ≤ aHi := by
    have : aLo ≤ aHi := by decide +kernel
    exact_mod_cast this
  have hlo0 : (0 : ℝ) ≤ aLo := by
    have : (0 : ℚ) ≤ aLo := by decide +kernel
    exact_mod_cast this
  have hc : ContinuousOn G (Set.Icc (aLo : ℝ) aHi) :=
    G_continuousOn.mono (fun x hx => le_trans hlo0 hx.1)
  have := intermediate_value_Icc hle hc ⟨G_lo_neg.le, G_hi_pos.le⟩
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := this
  exact ⟨a, h1, h2, h3⟩

/-- the closure equation (27) has a root `α` with `α⁻¹ ∈ [137.03599915, 137.03599925]`. -/
theorem exists_F_root : ∃ a : ℝ, F a = 0 ∧ 137.03599915 ≤ 1 / a ∧ 1 / a ≤ 137.03599925 := by
  obtain ⟨a, h1, h2, h3⟩ := exists_root
  have hlo : (0 : ℝ) < aLo := by
    have : (0 : ℚ) < aLo := by decide +kernel
    exact_mod_cast this
  have ha : 0 < a := lt_of_lt_of_le hlo h1
  refine ⟨a, F_zero_of_G_zero ha.le h3, ?_, ?_⟩
  · rw [le_div_iff₀ ha]
    have : (aHi : ℝ) = 100000000 / 13703599915 := by unfold aHi; norm_num
    rw [this] at h2
    rw [le_div_iff₀ (by norm_num)] at h2
    nlinarith
  · rw [div_le_iff₀ ha]
    have : (aLo : ℝ) = 100000000 / 13703599925 := by unfold aLo; norm_num
    rw [this] at h1
    rw [div_le_iff₀ (by norm_num)] at h1
    nlinarith

/-- the closure root is within `1.7×10⁻⁷` of the EP input `1/α = 137.035999084` (relative `1.3×10⁻⁹`). -/
theorem root_close_to_input : ∃ a : ℝ, F a = 0 ∧ |1 / a - 137.035999084| < 1.7e-7 := by
  obtain ⟨a, hF, h1, h2⟩ := exists_F_root
  refine ⟨a, hF, ?_⟩
  rw [abs_lt]; constructor <;> linarith


/-- replacing the EP input by the closure root changes `α^11` (the prefactor of `m₀`) by a relative amount below `3×10⁻⁸`, far below `σ_{m₀}/m₀ = 1.12×10⁻⁵`. -/
theorem alpha11_shift {a : ℝ} (ha : |1 / a - 137.035999084| < 1.7e-7) :
    |(a / YMEP.AlphaParams.alpha) ^ 11 - 1| < 3e-8 := by
  have hα : YMEP.AlphaParams.alpha = 1 / 137.035999084 := rfl
  rw [abs_lt] at ha
  obtain ⟨l, u⟩ := ha
  have hpos : 0 < 1 / a := by linarith
  have ha0 : 0 < a := by
    have := one_div_pos.mp hpos
    exact this
  have e : a / YMEP.AlphaParams.alpha = 137.035999084 / (1 / a) := by
    rw [hα]; field_simp
  rw [e]
  set y := 1 / a with hy
  have hlo : (1 - 2e-9 : ℝ) ≤ 137.035999084 / y := by
    rw [le_div_iff₀ hpos]; nlinarith
  have hhi : 137.035999084 / y ≤ 1 + 2e-9 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have hx0 : (0 : ℝ) ≤ 137.035999084 / y := by positivity
  have p1 : (137.035999084 / y) ^ 11 ≤ (1 + 2e-9 : ℝ) ^ 11 := pow_le_pow_left₀ hx0 hhi 11
  have p2 : (1 - 2e-9 : ℝ) ^ 11 ≤ (137.035999084 / y) ^ 11 := pow_le_pow_left₀ (by norm_num) hlo 11
  have q1 : (1 + 2e-9 : ℝ) ^ 11 < 1 + 3e-8 := by norm_num
  have q2 : 1 - 3e-8 < (1 - 2e-9 : ℝ) ^ 11 := by norm_num
  rw [abs_lt]; constructor <;> linarith

end YMEP.TFPT

