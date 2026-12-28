import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# YMEP.BallArith — certified midpoint–radius ("ball") arithmetic over `ℚ`
-/

namespace YMEP.BA

open Real

structure Ball where
  c : ℚ
  r : ℚ
  deriving DecidableEq

def Mem (x : ℝ) (B : Ball) : Prop := |x - (B.c : ℝ)| ≤ (B.r : ℝ)

theorem Mem.r_nonneg {x : ℝ} {B : Ball} (h : Mem x B) : (0 : ℝ) ≤ B.r :=
  le_trans (abs_nonneg _) h

def const (q : ℚ) : Ball := ⟨q, 0⟩

theorem mem_const (q : ℚ) : Mem (q : ℝ) (const q) := by simp [Mem, const]

def add (A B : Ball) : Ball := ⟨A.c + B.c, A.r + B.r⟩
def neg (A : Ball) : Ball := ⟨-A.c, A.r⟩
def sub (A B : Ball) : Ball := add A (neg B)
def mul (A B : Ball) : Ball := ⟨A.c * B.c, |A.c| * B.r + |B.c| * A.r + A.r * B.r⟩
def smul (q : ℚ) (A : Ball) : Ball := mul (const q) A

theorem mem_add {x y : ℝ} {A B : Ball} (hx : Mem x A) (hy : Mem y B) : Mem (x + y) (add A B) := by
  unfold Mem add at *
  push_cast
  calc |x + y - (↑A.c + ↑B.c)| = |(x - A.c) + (y - B.c)| := by ring_nf
    _ ≤ |x - A.c| + |y - B.c| := abs_add_le _ _
    _ ≤ _ := add_le_add hx hy

theorem mem_neg {x : ℝ} {A : Ball} (hx : Mem x A) : Mem (-x) (neg A) := by
  unfold Mem neg at *
  push_cast
  rw [show -x - -(A.c : ℝ) = -(x - A.c) by ring, abs_neg]; exact hx

theorem mem_sub {x y : ℝ} {A B : Ball} (hx : Mem x A) (hy : Mem y B) : Mem (x - y) (sub A B) := by
  have := mem_add hx (mem_neg hy)
  rwa [← sub_eq_add_neg] at this

theorem mem_mul {x y : ℝ} {A B : Ball} (hx : Mem x A) (hy : Mem y B) : Mem (x * y) (mul A B) := by
  unfold Mem mul at *
  push_cast
  have e : x * y - (A.c : ℝ) * B.c = (x - A.c) * (y - B.c) + A.c * (y - B.c) + B.c * (x - A.c) := by ring
  rw [e]
  have h1 : |(x - A.c) * (y - B.c)| ≤ A.r * B.r := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
  have h2 : |(A.c : ℝ) * (y - B.c)| ≤ |(A.c : ℝ)| * B.r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h3 : |(B.c : ℝ) * (x - A.c)| ≤ |(B.c : ℝ)| * A.r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  calc _ ≤ |(x - A.c) * (y - B.c) + A.c * (y - B.c)| + |(B.c : ℝ) * (x - A.c)| := abs_add_le _ _
    _ ≤ |(x - A.c) * (y - B.c)| + |(A.c : ℝ) * (y - B.c)| + |(B.c : ℝ) * (x - A.c)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem mem_smul {x : ℝ} {A : Ball} (q : ℚ) (hx : Mem x A) : Mem ((q : ℝ) * x) (smul q A) :=
  mem_mul (mem_const q) hx

/-- reciprocal, valid when `r < |c|`; otherwise the (sound but uninformative) fallback is never used because callers check. -/
def inv (A : Ball) : Ball := ⟨1 / A.c, A.r / (|A.c| * (|A.c| - A.r))⟩

theorem mem_inv {x : ℝ} {A : Ball} (hx : Mem x A) (hr : A.r < |A.c|) : Mem (1 / x) (inv A) := by
  unfold Mem inv at *
  have hr' : (A.r : ℝ) < |(A.c : ℝ)| := by exact_mod_cast hr
  have hxpos : 0 < |x| := by
    have : |(A.c : ℝ)| - A.r ≤ |x| := by
      have := abs_sub_abs_le_abs_sub (A.c : ℝ) x
      rw [abs_sub_comm] at this
      linarith
    linarith
  have hc : (A.c : ℝ) ≠ 0 := by
    intro h; rw [h] at hr'; simp at hr'; have h0 : (0:ℚ) ≤ A.r := by exact_mod_cast Mem.r_nonneg hx
    linarith
  have hx0 : x ≠ 0 := abs_pos.mp hxpos
  push_cast
  have e : 1 / x - 1 / (A.c : ℝ) = ((A.c : ℝ) - x) / (x * A.c) := by field_simp
  rw [e, abs_div, abs_mul, abs_sub_comm]
  have hcpos : 0 < |(A.c : ℝ)| := abs_pos.mpr hc
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have hlow : |(A.c : ℝ)| - A.r ≤ |x| := by
    have := abs_sub_abs_le_abs_sub (A.c : ℝ) x
    rw [abs_sub_comm] at this
    linarith
  have hrn := Mem.r_nonneg hx
  calc |x - (A.c : ℝ)| * (|(A.c : ℝ)| * (|(A.c : ℝ)| - A.r)) ≤ A.r * (|(A.c : ℝ)| * (|(A.c : ℝ)| - A.r)) := by
        gcongr
    _ ≤ A.r * (|x| * |(A.c : ℝ)|) := by
        have : |(A.c : ℝ)| * (|(A.c : ℝ)| - A.r) ≤ |x| * |(A.c : ℝ)| := by nlinarith
        gcongr
    _ = _ := by ring

def div (A B : Ball) : Ball := mul A (inv B)

theorem mem_div {x y : ℝ} {A B : Ball} (hx : Mem x A) (hy : Mem y B) (hr : B.r < |B.c|) :
    Mem (x / y) (div A B) := by
  have := mem_mul hx (mem_inv hy hr)
  unfold div
  rw [div_eq_mul_one_div x y]
  exact this

/-- ball from strict bounds. -/
def ofBounds (lo hi : ℚ) : Ball := ⟨(lo + hi) / 2, (hi - lo) / 2⟩

theorem mem_ofBounds {x : ℝ} {lo hi : ℚ} (h1 : (lo : ℝ) < x) (h2 : x < hi) : Mem x (ofBounds lo hi) := by
  unfold Mem ofBounds
  push_cast
  rw [abs_le]; constructor <;> linarith

/-- square root with an (untrusted) rational hint `s > 0`: `|√x − s| ≤ (r + |c − s²|)/s`. -/
def sqrtB (A : Ball) (s : ℚ) : Ball :=
  if 0 < s ∧ A.r < A.c then ⟨s, (A.r + |A.c - s ^ 2|) / s⟩ else ⟨0, |A.c| + A.r + 1⟩

theorem mem_sqrt {x : ℝ} {A : Ball} (hx : Mem x A) (s : ℚ) : Mem (Real.sqrt x) (sqrtB A s) := by
  unfold sqrtB
  have hrn := Mem.r_nonneg hx
  have hxr := (abs_le.mp hx)
  split_ifs with h
  · obtain ⟨hs, hrc⟩ := h
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hrc' : (A.r : ℝ) < A.c := by exact_mod_cast hrc
    have hx0 : 0 ≤ x := by linarith [hxr.1]
    unfold Mem
    push_cast
    have key : |Real.sqrt x - s| * (Real.sqrt x + s) = |x - (s : ℝ) ^ 2| := by
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt x + s by positivity), ← abs_mul]
      congr 1
      have := Real.sq_sqrt hx0
      nlinarith
    have hbound : |x - (s : ℝ) ^ 2| ≤ A.r + |(A.c : ℝ) - (s : ℝ) ^ 2| := by
      calc |x - (s : ℝ) ^ 2| = |(x - A.c) + (A.c - (s : ℝ) ^ 2)| := by ring_nf
        _ ≤ |x - A.c| + |(A.c : ℝ) - (s : ℝ) ^ 2| := abs_add_le _ _
        _ ≤ _ := by have hx' : |x - (A.c : ℝ)| ≤ A.r := hx; linarith
    rw [le_div_iff₀ hs']
    have hsq := Real.sqrt_nonneg x
    calc |Real.sqrt x - s| * s ≤ |Real.sqrt x - s| * (Real.sqrt x + s) := by
          gcongr; linarith
      _ ≤ _ := by rw [key]; exact hbound
  · unfold Mem
    push_cast
    have hsq := Real.sqrt_nonneg x
    have hxa : x ≤ |(A.c : ℝ)| + A.r := by
      have := (abs_le.mp hx).2
      have h2 : (A.c : ℝ) ≤ |(A.c : ℝ)| := le_abs_self _
      linarith
    have hca := abs_nonneg (A.c : ℝ)
    rw [sub_zero, abs_of_nonneg hsq]
    by_cases hx0 : 0 ≤ x
    · have := Real.sq_sqrt hx0
      nlinarith [sq_nonneg (Real.sqrt x - 1)]
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hx0).le]
      linarith


/-! ### Lipschitz bounds -/

theorem abs_sin_le_abs_nonneg {u : ℝ} (h : 0 ≤ u) : |sin u| ≤ u := by
  by_cases h1 : 1 ≤ u
  · exact le_trans (Real.abs_sin_le_one u) h1
  · push Not at h1
    have h0 : 0 ≤ sin u := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_gt_three])
    rw [abs_of_nonneg h0]; exact Real.sin_le h

theorem abs_sin_le_abs' (u : ℝ) : |sin u| ≤ |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; exact abs_sin_le_abs_nonneg h
  · rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg]; exact abs_sin_le_abs_nonneg (neg_nonneg.mpr h)

theorem abs_sin_sub_sin_le (a b : ℝ) : |sin a - sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  have h1 := abs_sin_le_abs' ((a - b) / 2)
  have h2 := Real.abs_cos_le_one ((a + b) / 2)
  have h3 : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div]; norm_num
  rw [h3] at h1
  have : |(2 : ℝ)| = 2 := by norm_num
  rw [this]
  have h4 := abs_nonneg (sin ((a - b) / 2))
  calc 2 * |sin ((a - b) / 2)| * |cos ((a + b) / 2)| ≤ 2 * (|a - b| / 2) * 1 := by
        gcongr
    _ = |a - b| := by ring

theorem abs_arctan_sub_arctan_le (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (s := Set.univ) (C := 1)
    (fun x _ => Real.differentiableAt_arctan x)
    (fun x _ => by
      rw [Real.deriv_arctan]
      simp only [Real.norm_eq_abs, one_div]
      rw [abs_of_pos (by positivity)]
      have : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
      exact inv_le_one_of_one_le₀ this)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-! ### Taylor polynomials with certified remainder -/

/-- `sin t ≈ Σ_{i<n} (−1)^i t^{2i+1}/(2i+1)!` in `ℚ`. -/
def sinPoly (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sinPoly t n + (-1) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

def sinRem (n : ℕ) : ℚ := 2 ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

theorem sinPoly_cast (t : ℚ) (n : ℕ) :
    ((sinPoly t n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (t : ℝ) ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp [sinPoly]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sinPoly]

theorem sin_taylor_nonneg {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) (n : ℕ) :
    |sin t - ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ)|
      ≤ t ^ (2 * n + 1) / (((2 * n + 1).factorial : ℕ) : ℝ) := by
  set f : ℕ → ℝ := fun i => t ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ) with hf
  have hfa : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    simp only [hf]
    have hfac : (((2 * (i + 1) + 1).factorial : ℕ) : ℝ) = ((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 2 : ℕ) : ℝ) * (((2 * i + 1).factorial : ℕ) : ℝ) := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    have hpos : (0 : ℝ) < (((2 * i + 1).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hp3 : (0 : ℝ) < ((2 * i + 3 : ℕ) : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((2 * i + 2 : ℕ) : ℝ) := by positivity
    have hge : t ^ 2 ≤ ((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 2 : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [div_le_div_iff₀ (by positivity) hpos]
    have e : t ^ (2 * (i + 1) + 1) = t ^ (2 * i + 1) * t ^ 2 := by ring
    rw [e]
    have : 0 ≤ t ^ (2 * i + 1) := by positivity
    calc t ^ (2 * i + 1) * t ^ 2 * (((2 * i + 1).factorial : ℕ) : ℝ)
        ≤ t ^ (2 * i + 1) * (((2 * i + 3 : ℕ) : ℝ) * ((2 * i + 2 : ℕ) : ℝ)) * (((2 * i + 1).factorial : ℕ) : ℝ) := by
          gcongr
      _ = _ := by ring
  have hfs : Summable f := (Real.hasSum_sinh t).summable
  have := alternating_series_error_bound f hfa hfs n
  have hs : ∑' i : ℕ, (-1 : ℝ) ^ i * f i = sin t := by
    rw [← (Real.hasSum_sin t).tsum_eq]
    congr 1; ext i; simp only [hf]; ring
  rw [hs] at this
  simpa [hf, mul_div_assoc] using this

theorem sin_taylor {t : ℝ} (h : |t| ≤ 2) (n : ℕ) :
    |sin t - ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ)|
      ≤ |t| ^ (2 * n + 1) / (((2 * n + 1).factorial : ℕ) : ℝ) := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    exact sin_taylor_nonneg h0 h n
  · rw [abs_of_nonpos h0] at h ⊢
    have := sin_taylor_nonneg (neg_nonneg.mpr h0) h n
    have e : ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ)
        = -∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (-t) ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Odd.neg_pow (odd_two_mul_add_one i)]
      ring
    rw [e, show sin t = -sin (-t) by rw [Real.sin_neg]; ring]
    rw [show -sin (-t) - -∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (-t) ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ)
        = -(sin (-t) - ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (-t) ^ (2 * i + 1) / (((2 * i + 1).factorial : ℕ) : ℝ)) by ring, abs_neg]
    exact this

theorem sin_core {z : ℝ} {t e : ℚ} (n : ℕ) (ht : |t| ≤ 2) (hz : |z - t| ≤ e) :
    |sin z - (sinPoly t n : ℚ)| ≤ (e + sinRem n : ℚ) := by
  have ht' : |(t : ℝ)| ≤ 2 := by exact_mod_cast ht
  have h1 := sin_taylor ht' n
  rw [← sinPoly_cast] at h1
  have h2 := abs_sin_sub_sin_le z t
  have h3 : |(t : ℝ)| ^ (2 * n + 1) / (((2 * n + 1).factorial : ℕ) : ℝ) ≤ (sinRem n : ℝ) := by
    unfold sinRem; push_cast
    gcongr
  push_cast
  calc |sin z - (sinPoly t n : ℝ)| = |(sin z - sin t) + (sin t - (sinPoly t n : ℝ))| := by ring_nf
    _ ≤ |sin z - sin t| + |sin t - (sinPoly t n : ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      have : |sin z - sin t| ≤ e := le_trans h2 hz
      linarith

def piLo : ℚ := 314159265358979323846 / 10 ^ 20
def eps : ℚ := 1 / 10 ^ 20

theorem pi_enc : |π - (piLo : ℝ)| ≤ (eps : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have e1 : (piLo : ℝ) = 3.14159265358979323846 := by unfold piLo; norm_num
  have e2 : (eps : ℝ) = 1 / 10 ^ 20 := by unfold eps; norm_num
  rw [e1, e2, abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith

def piB : Ball := ⟨piLo, eps⟩

theorem mem_pi : Mem π piB := pi_enc

def sinPt (t e2 : ℚ) (n : ℕ) : Ball :=
  if |t| ≤ 2 then ⟨sinPoly t n, e2 + sinRem n⟩ else ⟨0, 1⟩

theorem mem_sinPt {x : ℝ} {t e2 : ℚ} (n : ℕ) (hz : ∃ z : ℝ, sin x = sin z ∧ |z - t| ≤ e2) :
    Mem (sin x) (sinPt t e2 n) := by
  unfold sinPt
  split_ifs with ht
  · obtain ⟨z, hxz, hz⟩ := hz
    have := sin_core n ht (show |z - (t : ℝ)| ≤ (e2 : ℝ) by exact_mod_cast hz)
    unfold Mem
    rw [hxz]
    simpa using this
  · unfold Mem
    simpa using Real.abs_sin_le_one x

/-- `sin` of a ball: `k` (period count) and `fl` (0: none, 1: `π − ·`, 2: `−π − ·`) are untrusted hints. -/
def sinB (B : Ball) (k : ℤ) (fl : ℕ) (n : ℕ := 14) : Ball :=
  let r0 := B.c - 2 * k * piLo
  let e1 := B.r + 2 * |(k : ℚ)| * eps
  if fl = 0 then sinPt r0 e1 n
  else if fl = 1 then sinPt (piLo - r0) (e1 + eps) n
  else sinPt (-piLo - r0) (e1 + eps) n

theorem mem_sin {x : ℝ} {B : Ball} (hx : Mem x B) (k : ℤ) (fl : ℕ) (n : ℕ) : Mem (sin x) (sinB B k fl n) := by
  have hk : |π - (piLo : ℝ)| ≤ eps := pi_enc
  have hy : |(x - k * (2 * π)) - ((B.c - 2 * k * piLo : ℚ) : ℝ)| ≤ ((B.r + 2 * |(k : ℚ)| * eps : ℚ) : ℝ) := by
    have hx' : |x - (B.c : ℝ)| ≤ B.r := hx
    push_cast
    have e : x - k * (2 * π) - ((B.c : ℝ) - 2 * k * piLo) = (x - B.c) - 2 * k * (π - piLo) := by ring
    rw [e]
    calc |(x - B.c) - 2 * k * (π - piLo)| ≤ |x - B.c| + |2 * (k : ℝ) * (π - piLo)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2]
        have hkk : |(k : ℝ)| = ((|(k : ℚ)| : ℚ) : ℝ) := by simp
        have : 2 * |(k : ℝ)| * |π - piLo| ≤ 2 * |(k : ℝ)| * eps := by gcongr
        rw [hkk] at this ⊢
        linarith
  have hs : sin x = sin (x - k * (2 * π)) := (Real.sin_sub_int_mul_two_pi x k).symm
  unfold sinB
  simp only []
  split_ifs with h0 h1
  · exact mem_sinPt n ⟨_, hs, hy⟩
  · refine mem_sinPt n ⟨π - (x - k * (2 * π)), ?_, ?_⟩
    · rw [hs, Real.sin_pi_sub]
    · push_cast
      have e : π - (x - k * (2 * π)) - ((piLo : ℝ) - ((B.c : ℝ) - 2 * k * piLo))
          = (π - piLo) - ((x - k * (2 * π)) - ((B.c : ℝ) - 2 * k * piLo)) := by ring
      rw [e]
      push_cast at hy
      calc _ ≤ |π - (piLo : ℝ)| + |(x - k * (2 * π)) - ((B.c : ℝ) - 2 * k * piLo)| := abs_sub _ _
        _ ≤ _ := by linarith
  · refine mem_sinPt n ⟨-π - (x - k * (2 * π)), ?_, ?_⟩
    · rw [hs]
      have : sin (-π - (x - k * (2 * π))) = sin (x - k * (2 * π)) := by
        rw [show -π - (x - k * (2 * π)) = -((x - k * (2 * π)) + π) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
      rw [this]
    · push_cast
      have e : -π - (x - k * (2 * π)) - (-(piLo : ℝ) - ((B.c : ℝ) - 2 * k * piLo))
          = -(π - piLo) - ((x - k * (2 * π)) - ((B.c : ℝ) - 2 * k * piLo)) := by ring
      rw [e]
      push_cast at hy
      calc _ ≤ |-(π - (piLo : ℝ))| + |(x - k * (2 * π)) - ((B.c : ℝ) - 2 * k * piLo)| := abs_sub _ _
        _ ≤ _ := by rw [abs_neg]; linarith


/-! ### arctan -/

def atanPoly (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanPoly y n + (-1) ^ n * y ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)

theorem atanPoly_cast (y : ℚ) (n : ℕ) :
    ((atanPoly y n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (y : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [atanPoly]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [atanPoly]

theorem atan_taylor {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (n : ℕ) :
    |arctan y - ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * y ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)|
      ≤ y ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
  set f : ℕ → ℝ := fun i => y ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) with hf
  have hfa : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    simp only [hf]
    have hp : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by positivity
    have hp3 : (0 : ℝ) < ((2 * (i + 1) + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hp3 hp]
    have e : y ^ (2 * (i + 1) + 1) = y ^ (2 * i + 1) * y ^ 2 := by ring
    rw [e]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hy3 : 0 ≤ y ^ (2 * i + 1) := by positivity
    have hle : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * (i + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc y ^ (2 * i + 1) * y ^ 2 * ((2 * i + 1 : ℕ) : ℝ) ≤ y ^ (2 * i + 1) * 1 * ((2 * (i + 1) + 1 : ℕ) : ℝ) := by
          gcongr
      _ = _ := by ring
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ y ^ 2) (by nlinarith)).mul_left y)
    simp only [hf]
    have hp : (1 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    calc y ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ y ^ (2 * i + 1) / 1 := by
          gcongr
      _ = y * (y ^ 2) ^ i := by rw [div_one]; ring
  have := alternating_series_error_bound f hfa hfs n
  have hs : ∑' i : ℕ, (-1 : ℝ) ^ i * f i = arctan y := by
    rw [← (Real.hasSum_arctan (x := y) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)).tsum_eq]
    congr 1; ext i; simp only [hf]; ring
  rw [hs] at this
  simpa [hf, mul_div_assoc] using this

def atanDirect (B : Ball) (n : ℕ) : Ball :=
  if 0 ≤ B.c ∧ B.c ≤ 1 / 2 then ⟨atanPoly B.c n, B.r + B.c ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)⟩ else ⟨0, 2⟩

theorem mem_atanDirect {x : ℝ} {B : Ball} (hx : Mem x B) (n : ℕ) : Mem (arctan x) (atanDirect B n) := by
  unfold atanDirect
  split_ifs with h
  · obtain ⟨h0, h1⟩ := h
    have h0' : (0 : ℝ) ≤ B.c := by exact_mod_cast h0
    have h1' : (B.c : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr h1
      simpa using this
    have t := atan_taylor h0' (by linarith) n
    rw [← atanPoly_cast] at t
    have l := abs_arctan_sub_arctan_le x B.c
    unfold Mem
    have hq : (((B.c ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)) : ℚ) : ℝ) = (B.c : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    show |arctan x - ((atanPoly B.c n : ℚ) : ℝ)| ≤ ((B.r + B.c ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ) : ℚ) : ℝ)
    rw [Rat.cast_add, hq]
    calc |arctan x - (atanPoly B.c n : ℝ)| = |(arctan x - arctan B.c) + (arctan B.c - (atanPoly B.c n : ℝ))| := by ring_nf
      _ ≤ |arctan x - arctan B.c| + |arctan B.c - (atanPoly B.c n : ℝ)| := abs_add_le _ _
      _ ≤ _ := by
        have hx' : |x - (B.c : ℝ)| ≤ B.r := hx
        linarith
  · unfold Mem
    have := Real.arctan_lt_pi_div_two x
    have := Real.neg_pi_div_two_lt_arctan x
    have := Real.pi_lt_four
    simp only [Rat.cast_zero, sub_zero, Rat.cast_ofNat]
    rw [abs_le]; constructor <;> linarith

/-- direct series for centres in `[−1/2, 1/2]` (odd symmetry for negative centres). -/
def atanSD (B : Ball) (n : ℕ) : Ball :=
  if 0 ≤ B.c then atanDirect B n else neg (atanDirect (neg B) n)

theorem mem_atanSD {x : ℝ} {B : Ball} (hx : Mem x B) (n : ℕ) : Mem (arctan x) (atanSD B n) := by
  unfold atanSD
  split_ifs with h
  · exact mem_atanDirect hx n
  · have := mem_neg (mem_atanDirect (mem_neg hx) n)
    rwa [Real.arctan_neg, neg_neg] at this

/-- `arctan` of a ball: direct for `|c| ≤ 1/2`; `π/2 − arctan(1/x)` for `c ≥ 2`;
`π/4 + arctan((x−1)/(x+1))` for the remaining centres with `r < c + 1`. -/
def atanB (B : Ball) (n : ℕ := 40) : Ball :=
  if |B.c| ≤ 1 / 2 then atanSD B n
  else if B.r < B.c ∧ 2 ≤ B.c then sub (smul (1 / 2) piB) (atanSD (inv B) n)
  else if B.r < B.c + 1 then
    add (smul (1 / 4) piB) (atanSD (mul (sub B (const 1)) (inv (add B (const 1)))) n)
  else ⟨0, 2⟩

theorem arctan_shift {x : ℝ} (hx : -1 < x) : arctan x = π / 4 + arctan ((x - 1) / (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hy : (x - 1) / (x + 1) < 1 := by rw [div_lt_one hx1]; linarith
  have h := Real.arctan_add (x := 1) (y := (x - 1) / (x + 1)) (by linarith)
  rw [Real.arctan_one] at h
  have e : (1 + (x - 1) / (x + 1)) / (1 - 1 * ((x - 1) / (x + 1))) = x := by
    field_simp; ring
  rw [e] at h
  linarith

theorem mem_atan {x : ℝ} {B : Ball} (hx : Mem x B) (n : ℕ) : Mem (arctan x) (atanB B n) := by
  have hx' : |x - (B.c : ℝ)| ≤ B.r := hx
  unfold atanB
  split_ifs with h1 h2 h3
  · exact mem_atanSD hx n
  · obtain ⟨hr, hc⟩ := h2
    have hr' : (B.r : ℝ) < B.c := by exact_mod_cast hr
    have hc' : (2 : ℝ) ≤ B.c := by exact_mod_cast hc
    have hxpos : 0 < x := by have := (abs_le.mp hx').1; linarith
    have hrabs : B.r < |B.c| := lt_of_lt_of_le hr (le_abs_self _)
    have hinv := mem_inv hx hrabs
    have e : arctan x = π / 2 - arctan (1 / x) := by
      rw [one_div, Real.arctan_inv_of_pos hxpos]; ring
    rw [e]
    have := mem_sub (mem_smul (1 / 2) mem_pi) (mem_atanSD hinv n)
    convert this using 2
    push_cast; ring
  · have hr' : (B.r : ℝ) < B.c + 1 := by exact_mod_cast h3
    have hxl : -1 < x := by have := (abs_le.mp hx').1; linarith
    have hxp : 0 < x + 1 := by linarith
    have hrr : (add B (const 1)).r < |(add B (const 1)).c| := by
      have h0 : (0 : ℚ) ≤ B.r := by exact_mod_cast Mem.r_nonneg hx
      have : (0:ℚ) < B.c + 1 := by linarith [h3]
      simp only [add, const, add_zero]
      rw [abs_of_pos this]; exact h3
    have hd := mem_mul (mem_sub hx (mem_const 1)) (mem_inv (mem_add hx (mem_const 1)) hrr)
    rw [arctan_shift hxl]
    have := mem_add (mem_smul (1 / 4 : ℚ) mem_pi) (mem_atanSD hd n)
    convert this using 2
    · push_cast; ring
    · congr 1
      rw [div_eq_mul_one_div]
      push_cast; ring_nf
  · unfold Mem
    have := Real.arctan_lt_pi_div_two x
    have := Real.neg_pi_div_two_lt_arctan x
    have := Real.pi_lt_four
    simp only [Rat.cast_zero, sub_zero, Rat.cast_ofNat]
    rw [abs_le]; constructor <;> linarith


/-! ### exp -/

def expPoly (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => expPoly t n + t ^ n / (n.factorial : ℚ)

theorem expPoly_cast (t : ℚ) (n : ℕ) :
    ((expPoly t n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (t : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) := by
  induction n with
  | zero => simp [expPoly]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [expPoly]

/-- `exp` of a ball with `|c| + r ≤ 1`: Taylor polynomial of degree `< n` at the centre, radius `6r` (Lipschitz, `e < 3`, `|e^h − 1| ≤ 2|h|`) plus the Taylor remainder. -/
def expSmall (B : Ball) (n : ℕ) : Ball :=
  ⟨expPoly B.c n, 6 * B.r + |B.c| ^ n * (((n + 1 : ℕ) : ℚ) / ((n.factorial : ℚ) * n))⟩

theorem mem_expSmall {x : ℝ} {B : Ball} (hx : Mem x B) (h : |B.c| + B.r ≤ 1) (n : ℕ) (hn : 0 < n) :
    Mem (Real.exp x) (expSmall B n) := by
  have hx' : |x - (B.c : ℝ)| ≤ B.r := hx
  have hr0 : (0 : ℝ) ≤ B.r := Mem.r_nonneg hx
  have h' : |(B.c : ℝ)| + B.r ≤ 1 := by exact_mod_cast h
  have hc1 : |(B.c : ℝ)| ≤ 1 := by linarith
  have hr1 : (B.r : ℝ) ≤ 1 := by have := abs_nonneg (B.c : ℝ); linarith
  have hxc : |x - (B.c : ℝ)| ≤ 1 := by linarith
  -- Lipschitz part
  have e1 : Real.exp x - Real.exp B.c = Real.exp B.c * (Real.exp (x - B.c) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have hexp3 : Real.exp B.c < 3 := by
    have : Real.exp B.c ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans (le_abs_self _) hc1)
    have h2 := Real.exp_one_lt_d9
    linarith
  have h2 := Real.abs_exp_sub_one_le hxc
  have l1 : |Real.exp x - Real.exp B.c| ≤ 6 * B.r := by
    rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : |Real.exp (x - B.c) - 1| ≤ 2 * B.r := le_trans h2 (by linarith)
    calc Real.exp B.c * |Real.exp (x - B.c) - 1| ≤ 3 * (2 * B.r) := by
          apply mul_le_mul hexp3.le this (abs_nonneg _) (by norm_num)
      _ = 6 * B.r := by ring
  -- Taylor part
  have t := Real.exp_bound hc1 hn
  rw [← expPoly_cast] at t
  have l2 : |Real.exp B.c - (expPoly B.c n : ℝ)| ≤ |(B.c : ℝ)| ^ n * (((n + 1 : ℕ) : ℝ) / (((n.factorial : ℕ) : ℝ) * n)) := by
    simpa using t
  unfold Mem expSmall
  push_cast
  calc |Real.exp x - (expPoly B.c n : ℝ)| = |(Real.exp x - Real.exp B.c) + (Real.exp B.c - (expPoly B.c n : ℝ))| := by ring_nf
    _ ≤ |Real.exp x - Real.exp B.c| + |Real.exp B.c - (expPoly B.c n : ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      have : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
      simp only [this] at l2 ⊢
      linarith

/-- `exp x = (exp (x/8))^8`, so a ball with `|c| + r ≤ 8` is handled by three squarings. -/
def expB (B : Ball) (n : ℕ := 14) : Ball :=
  let y := expSmall (smul (1 / 8) B) n
  let y2 := mul y y
  let y4 := mul y2 y2
  mul y4 y4

theorem mem_expB {x : ℝ} {B : Ball} (hx : Mem x B) (h : |B.c| + B.r ≤ 8) (n : ℕ) (hn : 0 < n) :
    Mem (Real.exp x) (expB B n) := by
  have hs : Mem (1 / 8 * x) (smul (1 / 8) B) := by
    have := mem_smul (1 / 8 : ℚ) hx
    simpa using this
  have hc : |(smul (1 / 8 : ℚ) B).c| + (smul (1 / 8 : ℚ) B).r ≤ 1 := by
    simp only [smul, mul, const, abs_mul, abs_div, abs_one]
    have : |B.c| / 8 + (|(1 / 8 : ℚ)| * B.r + |B.c| * 0 + 0 * B.r) ≤ 1 := by
      have e : |(1 / 8 : ℚ)| = 1 / 8 := by norm_num
      rw [e]; nlinarith [h]
    have e2 : |B.c| / 8 = 8⁻¹ * |B.c| := by ring
    simp only [smul, mul, const, abs_div, abs_one] at *
    nlinarith [this, h]
  have hy := mem_expSmall hs hc n hn
  have hyy := mem_mul hy hy
  have hy4 := mem_mul hyy hyy
  have hy8 := mem_mul hy4 hy4
  unfold expB
  have e : Real.exp x = (Real.exp (1 / 8 * x) * Real.exp (1 / 8 * x)) * (Real.exp (1 / 8 * x) * Real.exp (1 / 8 * x)) *
      ((Real.exp (1 / 8 * x) * Real.exp (1 / 8 * x)) * (Real.exp (1 / 8 * x) * Real.exp (1 / 8 * x))) := by
    have e8 : Real.exp x = Real.exp (1 / 8 * x) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e8]; ring
  rw [e]
  exact hy8

end YMEP.BA

