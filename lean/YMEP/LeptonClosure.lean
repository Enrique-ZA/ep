import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import YMEP.AlphaParams
import YMEP.ScanCPort
import YMEP.M0Numerics

/-!
# YMEP.LeptonClosure — the self-consistent lepton ratio `R*`

Statements proved: `log_enclosure_lower`, `log_enclosure_upper`, `log_enclosure` (general `x ≥ 1`); `log10_bounds`, `logR0_bounds`;
`F_eq_lepStep` (`F` is `ScanC.lepStep`); `apiC_bounds`, `xiB_bounds`, `Ac_bounds`, `Bc_bounds`; `F_R0_bounds`;
`F_maps`, `F_lipschitz` (constant `1/50000` on `[200,210]`); `g_contracting`; `Rstar_fixed`, `Rstar_unique`;
`Rstar_apriori` (iteration error); `three_iterations_close` (`≤ 10⁻¹³` after three iterations from any start in the interval);
`Rstar_bounds` (`206.76838 < R* < 206.76839`).
-/

namespace YMEP.Lepton

open Real

/-! ## Certified `log` by the atanh series -/

/-- term of the series `2 Σ u^{2k+1}/(2k+1)`. -/
noncomputable def atanhTerm (u : ℝ) (k : ℕ) : ℝ := 2 * (1 / (2 * (k : ℝ) + 1)) * u ^ (2 * k + 1)

theorem atanhTerm_nonneg {u : ℝ} (h0 : 0 ≤ u) (k : ℕ) : 0 ≤ atanhTerm u k := by
  unfold atanhTerm; positivity

theorem atanh_hasSum {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    HasSum (atanhTerm u) (log (1 + u) - log (1 - u)) := by
  have : |u| < 1 := by rw [abs_of_nonneg h0]; exact h1
  exact Real.hasSum_log_sub_log_of_abs_lt_one this

theorem log_enclosure_lower {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, atanhTerm u k ≤ log (1 + u) - log (1 - u) :=
  sum_le_hasSum (Finset.range n) (fun k _ => atanhTerm_nonneg h0 k) (atanh_hasSum h0 h1)

theorem log_enclosure_upper {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    log (1 + u) - log (1 - u) ≤
      ∑ k ∈ Finset.range n, atanhTerm u k + 2 / (2 * n + 1) * u ^ (2 * n + 1) / (1 - u ^ 2) := by
  have H := atanh_hasSum h0 h1
  have H' := (hasSum_nat_add_iff' n).mpr H
  have hq : u ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg u) hq).mul_left (2 / (2 * (n : ℝ) + 1) * u ^ (2 * n + 1))
  have hle : ∀ k : ℕ, atanhTerm u (k + n) ≤ 2 / (2 * (n : ℝ) + 1) * u ^ (2 * n + 1) * (u ^ 2) ^ k := by
    intro k
    unfold atanhTerm
    have hpow : u ^ (2 * (k + n) + 1) = u ^ (2 * n + 1) * (u ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hpow]
    have hn : (0:ℝ) < 2 * (n:ℝ) + 1 := by positivity
    have hkn : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n:ℝ) + 1) := by
      apply one_div_le_one_div_of_le hn; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hp : 0 ≤ u ^ (2 * n + 1) * (u ^ 2) ^ k := by positivity
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (u ^ (2 * n + 1) * (u ^ 2) ^ k)
        ≤ 2 * (1 / (2 * (n:ℝ) + 1)) * (u ^ (2 * n + 1) * (u ^ 2) ^ k) := by gcongr
      _ = 2 / (2 * (n : ℝ) + 1) * u ^ (2 * n + 1) * (u ^ 2) ^ k := by ring
  have := hasSum_le hle H' hg
  have e : 2 / (2 * (n:ℝ) + 1) * u ^ (2 * n + 1) * (1 - u ^ 2)⁻¹ =
      2 / (2 * n + 1) * u ^ (2 * n + 1) / (1 - u ^ 2) := by ring
  linarith [this, e]

/-- for `x ≥ 1`, `log x` between a partial sum and the partial sum plus a geometric tail, in `u = (x−1)/(x+1)`. -/
theorem log_enclosure {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, atanhTerm ((x - 1) / (x + 1)) k ≤ log x ∧
    log x ≤ ∑ k ∈ Finset.range n, atanhTerm ((x - 1) / (x + 1)) k
      + 2 / (2 * n + 1) * ((x - 1) / (x + 1)) ^ (2 * n + 1) / (1 - ((x - 1) / (x + 1)) ^ 2) := by
  have hx1 : 0 < x + 1 := by linarith
  have h0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hx1.le
  have h1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one hx1]; linarith
  have hlog : log (1 + (x - 1) / (x + 1)) - log (1 - (x - 1) / (x + 1)) = log x := by
    have a : 1 + (x - 1) / (x + 1) = 2 * x / (x + 1) := by field_simp; ring
    have b : 1 - (x - 1) / (x + 1) = 2 / (x + 1) := by field_simp; ring
    rw [a, b, ← log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have lo := log_enclosure_lower h0 h1 n
  have up := log_enclosure_upper h0 h1 n
  rw [hlog] at lo up
  exact ⟨lo, up⟩

/-! ## The map `F(R) = N_μ/(1 + A − B ln R)` -/

open YMEP.AlphaParams

noncomputable def apiC : ℝ := alpha / (2 * π)
noncomputable def xiB : ℝ := alpha * (1 - alpha * π * cos (π / 10) ^ 2)
noncomputable def Bc : ℝ := apiC * xiB
noncomputable def Ac : ℝ := apiC + apiC * xiB * (log 10 / (2 * π)) * (1 - 1 / 207)
noncomputable def delta (R : ℝ) : ℝ := Ac - Bc * log R
noncomputable def F (R : ℝ) : ℝ := 207 / (1 + delta R)

theorem F_eq_lepStep (R : ℝ) : F R = YMEP.ScanC.lepStep alpha xiB 10 207 R := by
  unfold F delta Ac Bc apiC YMEP.ScanC.lepStep YMEP.ScanC.deltaE deltaQED deltaBE
  congr 1
  ring

theorem alpha_eq : alpha = 1 / 137.035999084 := rfl

theorem apiC_bounds :
    (1 / 137.035999084) / (2 * 3.141593) < apiC ∧ apiC < (1 / 137.035999084) / (2 * 3.141592) := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  unfold apiC alpha
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem xiB_bounds :
    (1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498) < xiB ∧
    xiB < (1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497) := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  obtain ⟨c1, c2⟩ := YMEP.M0Num.cos2_bounds
  unfold xiB alpha
  have ha : (0:ℝ) < 1 / 137.035999084 := by norm_num
  constructor
  · have h : (1 / 137.035999084) * π * cos (π / 10) ^ 2 < (1 / 137.035999084) * 3.141593 * 0.904508498 := by
      gcongr
    nlinarith
  · have h : (1 / 137.035999084) * 3.141592 * 0.904508497 < (1 / 137.035999084) * π * cos (π / 10) ^ 2 := by
      gcongr
    nlinarith

/-! ## Certified logarithms used below -/

theorem log10_bounds : 2.302585091 < log 10 ∧ log 10 < 2.302585094 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h10 : log 10 = 3 * log 2 + log (5 / 4) := by
    have : (10:ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  obtain ⟨e1, e2⟩ := log_enclosure (x := 5 / 4) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanhTerm] at e1 e2
  norm_num at e1 e2
  constructor <;> linarith

theorem logR0_bounds : 5.33159923 < log 206.768380734 ∧ log 206.768380734 < 5.33159924 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hR : log 206.768380734 = 7 * log 2 + log (206.768380734 / 128) := by
    have : (206.768380734 : ℝ) = 2 ^ 7 * (206.768380734 / 128) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast
    norm_num
  obtain ⟨e1, e2⟩ := log_enclosure (x := 206.768380734 / 128) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanhTerm] at e1 e2
  norm_num at e1 e2
  constructor <;> linarith

/-! ## Tight bounds on `A` and `B` -/

theorem Ac_bounds :
    ((1 / 137.035999084) / (2 * 3.141593)) *
      (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498)) *
        (2.302585091 / (2 * 3.141593)) * (1 - 1 / 207)) < Ac ∧
    Ac < ((1 / 137.035999084) / (2 * 3.141592)) *
      (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497)) *
        (2.302585094 / (2 * 3.141592)) * (1 - 1 / 207)) := by
  obtain ⟨a1, a2⟩ := apiC_bounds
  obtain ⟨x1, x2⟩ := xiB_bounds
  obtain ⟨l1, l2⟩ := log10_bounds
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hA : Ac = apiC * (1 + xiB * (log 10 / (2 * π)) * (1 - 1 / 207)) := by unfold Ac; ring
  rw [hA]
  have hx0 : 0 < xiB := lt_trans (by norm_num [alpha_eq]) x1
  have ha0 : 0 < apiC := lt_trans (by norm_num) a1
  constructor
  · gcongr
  · gcongr

theorem Bc_bounds :
    ((1 / 137.035999084) / (2 * 3.141593)) *
      ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498)) < Bc ∧
    Bc < ((1 / 137.035999084) / (2 * 3.141592)) *
      ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497)) := by
  obtain ⟨a1, a2⟩ := apiC_bounds
  obtain ⟨x1, x2⟩ := xiB_bounds
  have hx0 : 0 < xiB := lt_trans (by norm_num [alpha_eq]) x1
  have ha0 : 0 < apiC := lt_trans (by norm_num) a1
  unfold Bc
  constructor
  · gcongr
  · gcongr

/-! ## `F(R₀)` for `R₀ = 206.768380734` -/

theorem F_R0_bounds : 206.7683806 < F 206.768380734 ∧ F 206.768380734 < 206.7683809 := by
  obtain ⟨A1, A2⟩ := Ac_bounds
  obtain ⟨B1, B2⟩ := Bc_bounds
  obtain ⟨L1, L2⟩ := logR0_bounds
  have hB0 : 0 < Bc := lt_trans (by norm_num) B1
  have hBL1 : Bc * log 206.768380734 <
      (((1 / 137.035999084) / (2 * 3.141592)) *
        ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497))) * 5.33159924 :=
    mul_lt_mul'' B2 L2 hB0.le (by linarith)
  have hBL2 : (((1 / 137.035999084) / (2 * 3.141593)) *
      ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498))) * 5.33159923 <
      Bc * log 206.768380734 :=
    mul_lt_mul'' B1 L1 (by norm_num) (by norm_num)
  have hdhi : delta 206.768380734 < (((1 / 137.035999084) / (2 * 3.141592)) * (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497)) * (2.302585094 / (2 * 3.141592)) * (1 - 1 / 207))) - (((1 / 137.035999084) / (2 * 3.141593)) * ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498))) * 5.33159923 := by
    unfold delta; linarith [A2, hBL2]
  have hdlo : (((1 / 137.035999084) / (2 * 3.141593)) * (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498)) * (2.302585091 / (2 * 3.141593)) * (1 - 1 / 207))) - (((1 / 137.035999084) / (2 * 3.141592)) * ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497))) * 5.33159924 < delta 206.768380734 := by
    unfold delta; linarith [A1, hBL1]
  have hpos : 0 < 1 + delta 206.768380734 := by
    have : (0:ℝ) < 1 + ((((1 / 137.035999084) / (2 * 3.141593)) * (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498)) * (2.302585091 / (2 * 3.141593)) * (1 - 1 / 207))) - (((1 / 137.035999084) / (2 * 3.141592)) * ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497))) * 5.33159924) := by norm_num
    linarith
  unfold F
  constructor
  · rw [lt_div_iff₀ hpos]
    have key : 206.7683806 * (1 + ((((1 / 137.035999084) / (2 * 3.141592)) * (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497)) * (2.302585094 / (2 * 3.141592)) * (1 - 1 / 207))) - (((1 / 137.035999084) / (2 * 3.141593)) * ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498))) * 5.33159923)) < (207:ℝ) := by norm_num
    nlinarith [hdhi, key]
  · rw [div_lt_iff₀ hpos]
    have key : (207:ℝ) < 206.7683809 * (1 + ((((1 / 137.035999084) / (2 * 3.141593)) * (1 + ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498)) * (2.302585091 / (2 * 3.141593)) * (1 - 1 / 207))) - (((1 / 137.035999084) / (2 * 3.141592)) * ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141592 * 0.904508497))) * 5.33159924)) := by norm_num
    nlinarith [hdlo, key]

/-! ## Contraction on `[200, 210]` -/

theorem Ac_loose : 0.00116 < Ac ∧ Ac < 0.00118 := by
  obtain ⟨A1, A2⟩ := Ac_bounds
  exact ⟨lt_trans (by norm_num) A1, lt_trans A2 (by norm_num)⟩

theorem Bc_loose : 8e-6 < Bc ∧ Bc < 8.5e-6 := by
  obtain ⟨B1, B2⟩ := Bc_bounds
  exact ⟨lt_trans (by norm_num) B1, lt_trans B2 (by norm_num)⟩

theorem log_le_six {R : ℝ} (hR : R ≤ 210) (h0 : 0 < R) : log R ≤ 6 := by
  rw [Real.log_le_iff_le_exp h0]
  have e : exp 6 = exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h1 := Real.exp_one_gt_d9
  have : (2.7182818283 : ℝ) ^ 6 < exp 1 ^ 6 := by gcongr
  linarith [show (210:ℝ) < 2.7182818283 ^ 6 by norm_num]

theorem delta_bounds {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) : 0.0011 < delta R ∧ delta R < 0.00118 := by
  obtain ⟨a1, a2⟩ := Ac_loose
  obtain ⟨b1, b2⟩ := Bc_loose
  have hR : 0 < R := by linarith
  have hl6 := log_le_six h2 hR
  have hl0 : 0 ≤ log R := Real.log_nonneg (by linarith)
  unfold delta
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl6 (by linarith : (0:ℝ) ≤ Bc)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Bc) hl0]

theorem F_maps {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) : 200 ≤ F R ∧ F R ≤ 210 := by
  obtain ⟨d1, d2⟩ := delta_bounds h1 h2
  unfold F
  have hp : 0 < 1 + delta R := by linarith
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

theorem abs_log_sub_log_le {a b : ℝ} (ha : 200 ≤ a) (hb : 200 ≤ b) :
    |log a - log b| ≤ |a - b| / 200 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have key : ∀ x y : ℝ, 200 ≤ x → x ≤ y → log y - log x ≤ (y - x) / 200 := by
    intro x y hx hxy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at this
    have e : y / x - 1 = (y - x) / x := by field_simp
    rw [e] at this
    have : (y - x) / x ≤ (y - x) / 200 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hx
    linarith
  rcases le_total a b with h | h
  · have := key a b ha h
    rw [abs_of_nonpos (by linarith [Real.log_le_log ha0 h]), abs_of_nonpos (by linarith)]
    linarith
  · have := key b a hb h
    rw [abs_of_nonneg (by linarith [Real.log_le_log hb0 h]), abs_of_nonneg (by linarith)]
    linarith

theorem F_lipschitz {a b : ℝ} (ha1 : 200 ≤ a) (ha2 : a ≤ 210) (hb1 : 200 ≤ b) (hb2 : b ≤ 210) :
    |F a - F b| ≤ (1 / 50000) * |a - b| := by
  obtain ⟨da1, da2⟩ := delta_bounds ha1 ha2
  obtain ⟨db1, db2⟩ := delta_bounds hb1 hb2
  obtain ⟨b1, b2⟩ := Bc_loose
  have hpa : 0 < 1 + delta a := by linarith
  have hpb : 0 < 1 + delta b := by linarith
  have e : F a - F b = 207 * (delta b - delta a) / ((1 + delta a) * (1 + delta b)) := by
    unfold F; field_simp; ring
  have hd : |delta b - delta a| ≤ Bc * (|a - b| / 200) := by
    have : delta b - delta a = Bc * (log a - log b) := by unfold delta; ring
    rw [this, abs_mul, abs_of_pos (by linarith : (0:ℝ) < Bc)]
    exact mul_le_mul_of_nonneg_left (abs_log_sub_log_le ha1 hb1) (by linarith)
  rw [e, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 207),
    abs_of_pos (mul_pos hpa hpb), div_le_iff₀ (mul_pos hpa hpb)]
  have hden : 1 ≤ (1 + delta a) * (1 + delta b) := by nlinarith
  have hab : 0 ≤ |a - b| := abs_nonneg _
  calc 207 * |delta b - delta a| ≤ 207 * (Bc * (|a - b| / 200)) := by gcongr
    _ ≤ 1 / 50000 * |a - b| * 1 := by nlinarith
    _ ≤ 1 / 50000 * |a - b| * ((1 + delta a) * (1 + delta b)) := by gcongr

/-! ## Banach fixed point on `[200, 210]` -/

/-- the closed interval as a subtype. -/
abbrev Iv : Type := Set.Icc (200 : ℝ) 210

instance : CompleteSpace Iv := isClosed_Icc.completeSpace_coe
instance : Nonempty Iv := ⟨⟨207, by norm_num, by norm_num⟩⟩

noncomputable def g : Iv → Iv := fun x => ⟨F x, F_maps x.2.1 x.2.2⟩

/-- contraction constant `1/50000`. -/
noncomputable def Kc : NNReal := ⟨1 / 50000, by norm_num⟩

theorem Kc_coe : (Kc : ℝ) = 1 / 50000 := rfl

theorem g_contracting : ContractingWith Kc g := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · rw [← NNReal.coe_lt_coe, Kc_coe]; norm_num
  · intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Kc_coe]
    exact F_lipschitz x.2.1 x.2.2 y.2.1 y.2.2

/-- the fixed point of `F`. -/
noncomputable def Rstar : ℝ := (ContractingWith.fixedPoint g g_contracting : Iv)

theorem Rstar_mem : 200 ≤ Rstar ∧ Rstar ≤ 210 :=
  (ContractingWith.fixedPoint g g_contracting).2

theorem Rstar_fixed : F Rstar = Rstar := by
  have h := ContractingWith.fixedPoint_isFixedPt (f := g) g_contracting
  have := congrArg Subtype.val h
  exact this

theorem Rstar_unique {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) (hF : F R = R) : R = Rstar := by
  have := ContractingWith.fixedPoint_unique g_contracting (x := (⟨R, h1, h2⟩ : Iv))
    (Subtype.ext hF)
  exact congrArg Subtype.val this

/-- a-priori error of the iteration `x ↦ F x`. -/
theorem Rstar_apriori (x : Iv) (n : ℕ) :
    |((g^[n] x : Iv) : ℝ) - Rstar| ≤ |(x : ℝ) - F x| * (1 / 50000) ^ n / (1 - 1 / 50000) := by
  have h := ContractingWith.apriori_dist_iterate_fixedPoint_le g_contracting x n
  rw [Subtype.dist_eq, Real.dist_eq] at h
  have hd : dist x (g x) = |(x : ℝ) - F x| := by
    rw [Subtype.dist_eq, Real.dist_eq]; rfl
  rw [hd] at h
  have e : ((1 : NNReal) - Kc : NNReal) = ((1:ℝ) - 1 / 50000 : ℝ) := by
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, Kc_coe]; norm_num)]; simp [Kc_coe]
  simpa [Kc_coe, Rstar, ENNReal.toReal, Real.dist_eq, hd] using h

/-- three iterations from any start in the interval are within `10⁻¹³` of `R*`. -/
theorem three_iterations_close (x : Iv) : |((g^[3] x : Iv) : ℝ) - Rstar| ≤ 1e-13 := by
  have h := Rstar_apriori x 3
  have hx : |(x : ℝ) - F x| ≤ 10 := by
    have := F_maps x.2.1 x.2.2
    rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2]
  refine h.trans ?_
  have : |(x : ℝ) - F x| * (1 / 50000) ^ 3 / (1 - 1 / 50000) ≤ 10 * (1 / 50000) ^ 3 / (1 - 1 / 50000) := by
    gcongr
  refine this.trans ?_
  norm_num

/-- `R*` within `2·10⁻⁷` of `206.768380734` (the value printed by `particles.c`). -/
theorem Rstar_bounds : 206.76838 < Rstar ∧ Rstar < 206.76839 := by
  obtain ⟨f1, f2⟩ := F_R0_bounds
  have hmem : (206.768380734 : ℝ) ∈ Set.Icc (200:ℝ) 210 := ⟨by norm_num, by norm_num⟩
  have h := ContractingWith.dist_le_of_fixedPoint g_contracting (⟨206.768380734, hmem⟩ : Iv)
    (ContractingWith.fixedPoint_isFixedPt (f := g) g_contracting)
  rw [Subtype.dist_eq, Real.dist_eq] at h
  have hd : dist (⟨206.768380734, hmem⟩ : Iv) (g ⟨206.768380734, hmem⟩) = |206.768380734 - F 206.768380734| := by
    rw [Subtype.dist_eq, Real.dist_eq]; rfl
  rw [hd] at h
  rw [Kc_coe] at h
  have hdF : |206.768380734 - F 206.768380734| ≤ 1.7e-7 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |206.768380734 - Rstar| ≤ 2e-7 := by
    refine h.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2]

end YMEP.Lepton
