import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# YMEP.TrigEnclosure — certified enclosures of `sin` and `arctan` (tools for `SlipNumerics`)

Statements proved: `sin_taylor`, `cos_taylor` (remainder bounds), `abs_sin_sub_sin_le`, `abs_cos_sub_cos_le`, `sin_enc0..3`
(enclosure of `sin x` from a rational centre after quarter-turn reduction), `arctan_enc` (alternating-series enclosure for `0 ≤ x < 1`).
-/

namespace YMEP.Trig

open Complex Finset

noncomputable def sinPolyC (x : ℂ) : ℂ := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800

theorem sin_taylor_C {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖sin x - sinPolyC x‖ ≤ ‖x‖ ^ 15 * (16/(15*1307674368000)) := by
  have key : sin x - sinPolyC x =
      (exp (-x * I) - ∑ m ∈ range 15, (-x * I) ^ m / m.factorial) * I / 2 -
      (exp (x * I) - ∑ m ∈ range 15, (x * I) ^ m / m.factorial) * I / 2 := by
    simp only [sinPolyC, sin, Finset.sum_range_succ, Nat.factorial, Finset.sum_range_zero]
    have h2 : I^2 = -1 := I_sq
    have e : ∀ n : ℕ, I^(n+2) = -I^n := fun n => by rw [pow_add, h2]; ring
    ring_nf
    simp only [I_sq]
    ring_nf
    have hI : ∀ k : ℕ, I^(2*k) = (-1)^k := fun k => by rw [pow_mul, I_sq]
    have h4 : I^4 = 1 := by have := hI 2; simp
    have h6 : I^6 = -1 := by have := hI 3; simp
    have h8 : I^8 = 1 := by have := hI 4; simp
    have h10 : I^10 = -1 := by have := hI 5; simp
    have h12 : I^12 = 1 := by have := hI 6; simp
    have h14 : I^14 = -1 := by have := hI 7; simp
    rw [h4, h6, h8, h10, h12, h14]
    ring
  rw [key]
  have b1 := Complex.exp_bound (x := -x * I) (by simpa using hx) (show 0 < 15 by norm_num)
  have b2 := Complex.exp_bound (x := x * I) (by simpa using hx) (show 0 < 15 by norm_num)
  have n1 : ‖-x * I‖ = ‖x‖ := by simp
  have n2 : ‖x * I‖ = ‖x‖ := by simp
  rw [n1] at b1; rw [n2] at b2
  calc _ ≤ ‖(exp (-x * I) - ∑ m ∈ range 15, (-x * I) ^ m / m.factorial) * I / 2‖ + ‖(exp (x * I) - ∑ m ∈ range 15, (x * I) ^ m / m.factorial) * I / 2‖ := norm_sub_le _ _
    _ ≤ ‖x‖ ^ 15 * (16/(15*1307674368000)) := by
      simp only [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      have : (Nat.succ 15 : ℝ) * ((Nat.factorial 15 : ℝ) * (15:ℕ))⁻¹ = 16/(15*1307674368000) := by
        norm_num [Nat.factorial]
      rw [this] at b1 b2
      linarith

noncomputable def cosPolyC (x : ℂ) : ℂ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200

theorem cos_taylor_C {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖cos x - cosPolyC x‖ ≤ ‖x‖ ^ 15 * (16/(15*1307674368000)) := by
  have key : cos x - cosPolyC x =
      (exp (-x * I) - ∑ m ∈ range 15, (-x * I) ^ m / m.factorial) / 2 +
      (exp (x * I) - ∑ m ∈ range 15, (x * I) ^ m / m.factorial) / 2 := by
    simp only [cosPolyC, cos, Finset.sum_range_succ, Nat.factorial, Finset.sum_range_zero]
    ring_nf
    simp only [I_sq]
    ring_nf
    have hI : ∀ k : ℕ, I^(2*k) = (-1)^k := fun k => by rw [pow_mul, I_sq]
    have h4 : I^4 = 1 := by have := hI 2; simp
    have h6 : I^6 = -1 := by have := hI 3; simp
    have h8 : I^8 = 1 := by have := hI 4; simp
    have h10 : I^10 = -1 := by have := hI 5; simp
    have h12 : I^12 = 1 := by have := hI 6; simp
    have h14 : I^14 = -1 := by have := hI 7; simp
    rw [h4, h6, h8, h10, h12, h14]
    ring
  rw [key]
  have b1 := Complex.exp_bound (x := -x * I) (by simpa using hx) (show 0 < 15 by norm_num)
  have b2 := Complex.exp_bound (x := x * I) (by simpa using hx) (show 0 < 15 by norm_num)
  have n1 : ‖-x * I‖ = ‖x‖ := by simp
  have n2 : ‖x * I‖ = ‖x‖ := by simp
  rw [n1] at b1; rw [n2] at b2
  calc _ ≤ ‖(exp (-x * I) - ∑ m ∈ range 15, (-x * I) ^ m / m.factorial) / 2‖ + ‖(exp (x * I) - ∑ m ∈ range 15, (x * I) ^ m / m.factorial) / 2‖ := norm_add_le _ _
    _ ≤ ‖x‖ ^ 15 * (16/(15*1307674368000)) := by
      simp only [norm_div, Complex.norm_ofNat]
      have : (Nat.succ 15 : ℝ) * ((Nat.factorial 15 : ℝ) * (15:ℕ))⁻¹ = 16/(15*1307674368000) := by
        norm_num [Nat.factorial]
      rw [this] at b1 b2
      linarith

/-! ## Real versions -/

noncomputable def sinPoly (x : ℝ) : ℝ :=
  x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800
noncomputable def cosPoly (x : ℝ) : ℝ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200

/-- remainder constant `16/(15·15!)` ≈ 8.2×10⁻¹³. -/
noncomputable def tayK : ℝ := 16 / (15 * 1307674368000)

theorem sin_taylor {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - sinPoly x| ≤ |x| ^ 15 * tayK := by
  have h := sin_taylor_C (x := (x : ℂ)) (by simpa using hx)
  have e : Complex.sin (x : ℂ) - sinPolyC (x : ℂ) = ((Real.sin x - sinPoly x : ℝ) : ℂ) := by
    simp [sinPolyC, sinPoly, Complex.ofReal_sin]
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [tayK] using h

theorem cos_taylor {x : ℝ} (hx : |x| ≤ 1) : |Real.cos x - cosPoly x| ≤ |x| ^ 15 * tayK := by
  have h := cos_taylor_C (x := (x : ℂ)) (by simpa using hx)
  have e : Complex.cos (x : ℂ) - cosPolyC (x : ℂ) = ((Real.cos x - cosPoly x : ℝ) : ℂ) := by
    simp [cosPolyC, cosPoly, Complex.ofReal_cos]
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [tayK] using h


/-! ## Lipschitz bounds and quarter-turn reduction -/

theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : |(2:ℝ)| = 2 := by norm_num
  rw [h3]
  have h4 : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div]; norm_num
  rw [h4] at h1
  have h5 := abs_nonneg (Real.sin ((a - b) / 2))
  nlinarith [abs_nonneg (a - b)]

theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h3 : |(-2:ℝ)| = 2 := by norm_num
  rw [h3]
  have h4 : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div]; norm_num
  rw [h4] at h1
  have h5 := abs_nonneg (Real.sin ((a - b) / 2))
  have h6 := abs_nonneg (Real.sin ((a + b) / 2))
  nlinarith [abs_nonneg (a - b)]

/-- value of `sin (r + q π/2)` for `q = 4m + j`. -/
noncomputable def qt (j : ℕ) (r : ℝ) : ℝ :=
  if j = 0 then Real.sin r else if j = 1 then Real.cos r else if j = 2 then -Real.sin r else -Real.cos r

noncomputable def qpoly (j : ℕ) (c : ℝ) : ℝ :=
  if j = 0 then sinPoly c else if j = 1 then cosPoly c else if j = 2 then -sinPoly c else -cosPoly c

theorem sin_quarter (r : ℝ) (m j : ℕ) (hj : j < 4) :
    Real.sin (r + ((4 * m + j : ℕ) : ℝ) * (Real.pi / 2)) = qt j r := by
  have e : r + ((4 * m + j : ℕ) : ℝ) * (Real.pi / 2) = (r + (j : ℝ) * (Real.pi / 2)) + (m : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [e, Real.sin_add_nat_mul_two_pi]
  interval_cases j
  · simp [qt]
  · simp [qt, Real.sin_add_pi_div_two]
  · have : r + ((2:ℕ):ℝ) * (Real.pi / 2) = r + Real.pi := by push_cast; ring
    rw [this, Real.sin_add_pi]; simp [qt]
  · have : r + ((3:ℕ):ℝ) * (Real.pi / 2) = (r + Real.pi / 2) + Real.pi := by push_cast; ring
    rw [this, Real.sin_add_pi, Real.sin_add_pi_div_two]; simp [qt]

theorem qt_sub_qpoly {r c w : ℝ} (j : ℕ) (hr : |r - c| ≤ w) (hc : |c| ≤ 1) (hj : j < 4) :
    |qt j r - qpoly j c| ≤ w + |c| ^ 15 * tayK := by
  have hs := abs_sin_sub_sin_le r c
  have hco := abs_cos_sub_cos_le r c
  have ts := sin_taylor hc
  have tc := cos_taylor hc
  interval_cases j
  · simp only [qt, qpoly]; norm_num
    calc |Real.sin r - sinPoly c| = |(Real.sin r - Real.sin c) + (Real.sin c - sinPoly c)| := by ring_nf
      _ ≤ _ := by have := abs_add_le (Real.sin r - Real.sin c) (Real.sin c - sinPoly c); linarith
  · simp only [qt, qpoly]; norm_num
    calc |Real.cos r - cosPoly c| = |(Real.cos r - Real.cos c) + (Real.cos c - cosPoly c)| := by ring_nf
      _ ≤ _ := by have := abs_add_le (Real.cos r - Real.cos c) (Real.cos c - cosPoly c); linarith
  · simp only [qt, qpoly]; norm_num
    have e : -Real.sin r + sinPoly c = -((Real.sin r - Real.sin c) + (Real.sin c - sinPoly c)) := by ring
    rw [e, abs_neg]
    have := abs_add_le (Real.sin r - Real.sin c) (Real.sin c - sinPoly c); linarith
  · simp only [qt, qpoly]; norm_num
    have e : -Real.cos r + cosPoly c = -((Real.cos r - Real.cos c) + (Real.cos c - cosPoly c)) := by ring
    rw [e, abs_neg]
    have := abs_add_le (Real.cos r - Real.cos c) (Real.cos c - cosPoly c); linarith

/-- **enclosure of `sin x`**: `x ∈ [xl,xh]`, `π ∈ (pl,ph)`, `q = 4m+j`, and the reduced interval
`[xl − qπ_h/2, xh − qπ_l/2] ⊆ [c−w, c+w]` with `|c| ≤ 1`. -/
theorem sin_enc {x xl xh pl ph c w : ℝ} (m j : ℕ) (hj : j < 4)
    (hx1 : xl ≤ x) (hx2 : x ≤ xh) (hp1 : pl < Real.pi) (hp2 : Real.pi < ph)
    (hl : c - w ≤ xl - ((4 * m + j : ℕ) : ℝ) * ph / 2)
    (hh : xh - ((4 * m + j : ℕ) : ℝ) * pl / 2 ≤ c + w) (hc : |c| ≤ 1) :
    |Real.sin x - qpoly j c| ≤ w + |c| ^ 15 * tayK := by
  set q : ℝ := ((4 * m + j : ℕ) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set r := x - q * (Real.pi / 2) with hr
  have hx : Real.sin x = qt j r := by
    rw [← sin_quarter r m j hj]; congr 1; rw [hr]; ring
  have h1 : c - w ≤ r := by
    have : q * ph / 2 ≥ q * Real.pi / 2 := by nlinarith
    rw [hr]; nlinarith
  have h2 : r ≤ c + w := by
    have : q * pl / 2 ≤ q * Real.pi / 2 := by nlinarith
    rw [hr]; nlinarith
  rw [hx]
  exact qt_sub_qpoly j (abs_le.mpr ⟨by linarith, by linarith⟩) hc hj

/-! ## `arctan` by the alternating series -/

/-- partial sum of the arctan series. -/
noncomputable def atanS (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))

theorem arctan_enc {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : ℕ) :
    atanS x (2 * k) ≤ Real.arctan x ∧ Real.arctan x ≤ atanS x (2 * k + 1) := by
  have hs := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have ht : Filter.Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (Real.arctan x)) := by
    have := hs.tendsto_sum_nat
    simpa [mul_div_assoc] using this
  have hanti : Antitone (fun i : ℕ => x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    refine antitone_nat_of_succ_le (fun i => ?_)
    have a1 : x ^ (2 * (i + 1) + 1) ≤ x ^ (2 * i + 1) := by
      apply pow_le_pow_of_le_one h0 h1.le; omega
    have a2 : (0:ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by positivity
    have a3 : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * (i + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have a4 : 0 ≤ x ^ (2 * (i + 1) + 1) := by positivity
    calc x ^ (2 * (i + 1) + 1) / ((2 * (i + 1) + 1 : ℕ) : ℝ) ≤ x ^ (2 * (i + 1) + 1) / ((2 * i + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left a4 a2 a3
      _ ≤ x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right a1 a2.le
  have hz : Filter.Tendsto (fun i : ℕ => x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    have a1 : x ^ (2 * i + 1) ≤ x ^ i := pow_le_pow_of_le_one h0 h1.le (by omega)
    have a2 : (1:ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have a4 : 0 ≤ x ^ (2 * i + 1) := by positivity
    calc x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ x ^ (2 * i + 1) / 1 := div_le_div_of_nonneg_left a4 one_pos a2
      _ ≤ x ^ i := by simpa using a1
  exact ⟨hanti.alternating_series_le_tendsto ht k, hanti.tendsto_le_alternating_series ht k⟩

/-! ## Smoke tests (the tools evaluate by `norm_num`) -/

theorem arctan_half_enc : 0.4636476 < Real.arctan (1 / 2) ∧ Real.arctan (1 / 2) < 0.4636477 := by
  have h := arctan_enc (x := 1 / 2) (by norm_num) (by norm_num) 12
  simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

end YMEP.Trig
