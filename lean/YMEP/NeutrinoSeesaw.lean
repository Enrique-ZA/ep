import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import YMEP.AlphaParams

/-!
# YMEP.NeutrinoSeesaw — neutrino masses

Statements proved:
* `lightEig_char`, `lightEig_schur`: the light eigenvalue satisfies `(λ − a)(λ − M) = c²` and the Feshbach–Schur fixed-point equation `λ = a − c²/(M − λ)`;
* `lightEig_bounds`: for `a < M`, `a − c²/(M − a) ≤ λ ≤ a − c²/(M − a + c²/(M − a))`;
* `seesaw_bounds`: for `a = 0` the light mass `−λ` lies in `[c²/(M + c²/M), c²/M]`;
* `R_box`: the 1σ box of the ratio `Δm²₂₁/Δm²₃₁` (normal ordering); `R_half`, `R_one`, `R_two`: the ratio of the families `m_k ∝ (N_k + δ_k)^p` with the model's lepton
  integers (`x_e ∈ (1.0011, 1.0012)`, `x_μ = 207`, `x_τ ∈ (3481.2, 3481.3)`) for `p = 1/2, 1, 2` lies outside `R_box`: the charged-lepton hierarchy under a
  universal heavy scale does not reproduce the neutrino hierarchy;
* `nu3_scale_candidate`: the arithmetic `α³ N_c/(4π²) · m₀ ∈ [5.0110, 5.0587]·10⁻⁸` MeV (the 1σ box of `√Δm²₃₁`) (V3TODO 6.2a, NU5).
-/

namespace YMEP.Nu

open Real

/-! ### the second-order elimination -/

/-- the light eigenvalue of `[[a, c],[c, M]]`. -/
noncomputable def lightEig (a c M : ℝ) : ℝ := (a + M) / 2 - √(((M - a) / 2) ^ 2 + c ^ 2)

theorem lightEig_char (a c M : ℝ) : (lightEig a c M - a) * (lightEig a c M - M) = c ^ 2 := by
  unfold lightEig
  have hs := Real.sq_sqrt (show 0 ≤ ((M - a) / 2) ^ 2 + c ^ 2 by positivity)
  nlinarith [hs]

theorem gap_pos {a c M : ℝ} (h : a < M) : 0 < M - lightEig a c M := by
  unfold lightEig
  have : 0 ≤ √(((M - a) / 2) ^ 2 + c ^ 2) := Real.sqrt_nonneg _
  linarith

theorem lightEig_schur {a c M : ℝ} (h : a < M) : lightEig a c M = a - c ^ 2 / (M - lightEig a c M) := by
  have hp := gap_pos (c := c) h
  have hc := lightEig_char a c M
  field_simp
  nlinarith [hc]

theorem lightEig_bounds {a c M : ℝ} (h : a < M) :
    a - c ^ 2 / (M - a) ≤ lightEig a c M ∧
      lightEig a c M ≤ a - c ^ 2 / (M - a + c ^ 2 / (M - a)) := by
  have hu : 0 < M - a := by linarith
  set s := √(((M - a) / 2) ^ 2 + c ^ 2) with hs
  have hs2 : s ^ 2 = ((M - a) / 2) ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : (M - a) / 2 ≤ s := by
    apply abs_le_of_sq_le_sq' _ hs0 |>.2
    nlinarith [sq_nonneg c]
  have hsu : s ≤ (M - a) / 2 + c ^ 2 / (M - a) := by
    have hpos : 0 ≤ (M - a) / 2 + c ^ 2 / (M - a) := by positivity
    apply abs_le_of_sq_le_sq' _ hpos |>.2
    have : ((M - a) / 2 + c ^ 2 / (M - a)) ^ 2 = ((M - a) / 2) ^ 2 + c ^ 2 + (c ^ 2 / (M - a)) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (c ^ 2 / (M - a))]
  have hlam : lightEig a c M = a - c ^ 2 / (M - lightEig a c M) := lightEig_schur h
  have hden : M - lightEig a c M = (M - a) / 2 + s := by unfold lightEig; rw [← hs]; ring
  constructor
  · rw [hlam]
    have h1 : M - a ≤ M - lightEig a c M := by rw [hden]; linarith
    have : c ^ 2 / (M - lightEig a c M) ≤ c ^ 2 / (M - a) :=
      div_le_div_of_nonneg_left (sq_nonneg c) hu h1
    linarith
  · rw [hlam]
    have h2 : M - lightEig a c M ≤ M - a + c ^ 2 / (M - a) := by rw [hden]; linarith
    have hp : 0 < M - lightEig a c M := gap_pos h
    have : c ^ 2 / (M - a + c ^ 2 / (M - a)) ≤ c ^ 2 / (M - lightEig a c M) :=
      div_le_div_of_nonneg_left (sq_nonneg c) hp h2
    linarith

/-- the light mass of `[[0, c],[c, M]]` (`a = 0`). -/
theorem seesaw_bounds {c M : ℝ} (h : 0 < M) :
    c ^ 2 / (M + c ^ 2 / M) ≤ -lightEig 0 c M ∧ -lightEig 0 c M ≤ c ^ 2 / M := by
  obtain ⟨h1, h2⟩ := lightEig_bounds (a := 0) (c := c) (M := M) h
  simp only [sub_zero, zero_sub] at h1 h2
  constructor
  · linarith [neg_div (M + c ^ 2 / M) (c ^ 2)]
  · linarith [neg_div M (c ^ 2)]

/-! ### the targets: the 1σ boxes of the global fit (NuFIT 6.0, normal ordering) -/

/-- `Δm²₂₁ ∈ [7.30, 7.68]·10⁻⁵ eV²` and `Δm²₃₁ ∈ [2.511, 2.559]·10⁻³ eV²` (best fit `7.49 ± 0.19`, `2.534 +0.025 −0.023`;
the values are taken from a 2026 preprint that tabulates NuFIT 6.0 and are to be checked against Table 1 of arXiv:2410.05380). -/
def R_box (R : ℝ) : Prop := 0.028527 ≤ R ∧ R ≤ 0.030585

theorem R_box_def (R : ℝ) : R_box R ↔ 0.028527 ≤ R ∧ R ≤ 0.030585 := Iff.rfl

/-! ### the universal-gap hierarchy of the charged-lepton integers -/

/-- `Δm²` ratio of the family `m_k ∝ x_k^p` is `(x₂^{2p} − x₁^{2p})/(x₃^{2p} − x₁^{2p})`; with the model's lepton integers
`x_e = 1 + δ_e ∈ (1.0011, 1.0012)`, `x_μ = 207`, `x_τ ∈ (3481.2, 3481.3)`. -/
noncomputable def Rp (p xe xm xt : ℝ) : ℝ := (xm ^ (2 * p) - xe ^ (2 * p)) / (xt ^ (2 * p) - xe ^ (2 * p))

theorem R_half {xe xt : ℝ} (he : 1.0011 < xe ∧ xe < 1.0012) (ht : 3481.2 < xt ∧ xt < 3481.3) :
    ¬ R_box ((207 - xe) / (xt - xe)) := by
  rintro ⟨h1, h2⟩
  have hd : 0 < xt - xe := by linarith [he.2, ht.1]
  rw [div_le_iff₀ hd] at h2
  nlinarith [he.1, he.2, ht.1, ht.2]

theorem R_one {xe xt : ℝ} (he : 1.0011 < xe ∧ xe < 1.0012) (ht : 3481.2 < xt ∧ xt < 3481.3) :
    ¬ R_box ((207 ^ 2 - xe ^ 2) / (xt ^ 2 - xe ^ 2)) := by
  rintro ⟨h1, h2⟩
  have hd : 0 < xt ^ 2 - xe ^ 2 := by nlinarith [he.2, ht.1]
  rw [le_div_iff₀ hd] at h1
  nlinarith [he.1, he.2, ht.1, ht.2]

theorem R_two {xe xt : ℝ} (he : 1.0011 < xe ∧ xe < 1.0012) (ht : 3481.2 < xt ∧ xt < 3481.3) :
    ¬ R_box ((207 ^ 4 - xe ^ 4) / (xt ^ 4 - xe ^ 4)) := by
  rintro ⟨h1, h2⟩
  have hd : 0 < xt ^ 4 - xe ^ 4 := by
    have : xe ^ 4 < xt ^ 4 := by
      apply pow_lt_pow_left₀ (by linarith [he.2, ht.1]) (by linarith [he.1]) (by norm_num)
    linarith
  rw [le_div_iff₀ hd] at h1
  have e4 : xe ^ 4 < 1.0012 ^ 4 := pow_lt_pow_left₀ he.2 (by linarith [he.1]) (by norm_num)
  have t4 : 3481.2 ^ 4 < xt ^ 4 := pow_lt_pow_left₀ ht.1 (by norm_num) (by norm_num)
  have m4 : (1.0011 : ℝ) ^ 4 < xe ^ 4 := pow_lt_pow_left₀ he.1 (by norm_num) (by norm_num)
  norm_num at e4 t4 m4
  nlinarith

/-! ### the scale: arithmetic of the open item NU5 -/

/-- `α³ N_c /(4π²) · m₀` with `N_c = 10`, `m₀ ∈ (0.510425, 0.510429)` MeV, lies in the 1σ box of `√Δm²₃₁`, i.e. `[5.0110, 5.0587]·10⁻⁸` MeV.
The expression is the model's two-loop factor `(α/2π)²` times the vertex factor `α N_c`; the structure that gives it as the scale is NU5 (V3TODO 6.2a). -/
theorem nu3_scale_candidate {m0 : ℝ} (hm : 0.510425 < m0 ∧ m0 < 0.510429) :
    5.0110e-8 ≤ YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0 ∧
      YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0 ≤ 5.0587e-8 := by
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have ha : 0 < YMEP.AlphaParams.alpha := by linarith
  have hπ : 0 < π := Real.pi_pos
  have c1 : (0.0072973 : ℝ) ^ 3 ≤ YMEP.AlphaParams.alpha ^ 3 := pow_le_pow_left₀ (by norm_num) a1.le 3
  have c2 : YMEP.AlphaParams.alpha ^ 3 ≤ (0.0072974 : ℝ) ^ 3 := pow_le_pow_left₀ ha.le a2.le 3
  have d1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p1.le 2
  have d2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ hπ.le p2.le 2
  have hd : 0 < 4 * π ^ 2 := by positivity
  have e : YMEP.AlphaParams.alpha ^ 3 * 10 / (4 * π ^ 2) * m0 = (YMEP.AlphaParams.alpha ^ 3 * 10 * m0) / (4 * π ^ 2) := by
    field_simp
  rw [e]
  have n1 : (0.0072973 : ℝ) ^ 3 * 10 * 0.510425 ≤ YMEP.AlphaParams.alpha ^ 3 * 10 * m0 := by
    have := mul_le_mul c1 hm.1.le (by norm_num) (by positivity)
    nlinarith [this]
  have n2 : YMEP.AlphaParams.alpha ^ 3 * 10 * m0 ≤ (0.0072974 : ℝ) ^ 3 * 10 * 0.510429 := by
    have := mul_le_mul c2 hm.2.le (by linarith [hm.1]) (by positivity)
    nlinarith [this]
  constructor
  · rw [le_div_iff₀ hd]
    have : 4 * π ^ 2 ≤ 4 * (3.1416 : ℝ) ^ 2 := by linarith
    have h5 : 5.0110e-8 * (4 * π ^ 2) ≤ 5.0110e-8 * (4 * (3.1416 : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left this (by norm_num)
    norm_num at h5 n1 ⊢
    linarith
  · rw [div_le_iff₀ hd]
    have : 4 * (3.1415 : ℝ) ^ 2 ≤ 4 * π ^ 2 := by linarith
    have h5 : 5.0587e-8 * (4 * (3.1415 : ℝ) ^ 2) ≤ 5.0587e-8 * (4 * π ^ 2) := by
      apply mul_le_mul_of_nonneg_left this (by norm_num)
    norm_num at h5 n2 ⊢
    linarith

end YMEP.Nu
