import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import YMEP.PhaseEvaluation
import YMEP.StrandEquation
import YMEP.AlphaParams

/-!
# Back-reaction series and physical selection of the frozen reference state

This module formalizes the resolution of Gap 3 in the topological mass derivation:
1. **Physical Selection Principle**: In semiclassical soliton quantization
   (Dashen–Hasslacher–Neveu 1974, Rajaraman 1982), quantum fluctuation modes
   scatter off the topological background characterized by the unperturbed
   winding integer $N \in \pi_1(S^1) = \mathbb{Z}$. The on-shell leading term
   of the Born/DHN expansion evaluates the scattering phase shift at the asymptotic
   unperturbed wavenumber $k = N$, giving the frozen reference state
   $q_1 = \mathrm{picardSeq}(N, a, C, 1) = N + \delta_{PN}(N)$.
2. **Back-Reaction Series**: The self-consistent eigenvalue condition $q_* = F_N(q_*)$
   generates the Picard iteration sequence $q_{n+1} = F_N(q_n)$ starting from $q_0 = N$.
   Because $L = a / C < 1 / 10$, each higher-order back-reaction correction shrinks
   geometrically by at least a factor of 10:
   $|q_{n+1} - q_n| \le (a / C)^n |\delta_{PN}(N)|$.
3. **Total Back-Reaction Bound**: The all-orders difference $|q_1 - q_*|$ between
   the frozen physical state and the exact self-consistent root is strictly bounded
   by $\frac{L}{1-L} |\delta_{PN}(N)| < 1/8$, inducing a rest-mass shift $< m_0 / 8$.
4. **Asymptotic Vanishing**: In the high-energy / large-$N$ limit, the back-reaction
   correction is bounded by $\mathcal{O}(1/N)$, proving that the bare reference
   evaluation $k = N$ is the asymptotically exact limit of the self-consistent root.
-/

namespace YMEP.BackReaction
open Real Set YMEP.PhaseEvaluation

/-- The Picard back-reaction sequence starting from the bare topological winding N. -/
noncomputable def picardSeq (N a C : ℝ) : ℕ → ℝ
  | 0 => N
  | n + 1 => step N a C (picardSeq N a C n)

@[simp]
theorem picardSeq_zero (N a C : ℝ) : picardSeq N a C 0 = N := rfl

@[simp]
theorem picardSeq_succ (N a C : ℝ) (n : ℕ) :
    picardSeq N a C (n + 1) = step N a C (picardSeq N a C n) := rfl

theorem picardSeq_one (N a C : ℝ) : picardSeq N a C 1 = step N a C N := rfl

/-- Consecutive step differences shrink by (a / C). -/
theorem picardSeq_step_le {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (N : ℝ) (n : ℕ) :
    |picardSeq N a C (n + 1) - picardSeq N a C n| ≤
      (a / C)^n * |step N a C N - N| := by
  induction n with
  | zero =>
    simp only [picardSeq_zero, picardSeq_succ, pow_zero, one_mul]
    rw [abs_sub_comm]
  | succ m ih =>
    rw [picardSeq_succ, picardSeq_succ N a C m]
    have hdist := step_distance ha hC N (picardSeq N a C (m + 1)) (picardSeq N a C m)
    calc
      |step N a C (picardSeq N a C (m + 1)) - step N a C (picardSeq N a C m)|
        ≤ (a / C) * |picardSeq N a C (m + 1) - picardSeq N a C m| := hdist
      _ ≤ (a / C) * ((a / C)^m * |step N a C N - N|) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg ha hC.le)
      _ = (a / C)^(m + 1) * |step N a C N - N| := by
        rw [pow_succ', mul_assoc]

/-- Distance from the n-th iterate to any fixed point contracts by (a / C)^n. -/
theorem picardSeq_dist_fp {N a C q : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    (hq : step N a C q = q) (n : ℕ) :
    |picardSeq N a C n - q| ≤ (a / C)^n * |N - q| := by
  induction n with
  | zero =>
    simp only [picardSeq_zero, pow_zero, one_mul, le_refl]
  | succ m ih =>
    rw [picardSeq_succ]
    have hdist := step_distance ha hC N (picardSeq N a C m) q
    rw [hq] at hdist
    calc
      |step N a C (picardSeq N a C m) - q| ≤ (a / C) * |picardSeq N a C m - q| := hdist
      _ ≤ (a / C) * ((a / C)^m * |N - q|) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg ha hC.le)
      _ = (a / C)^(m + 1) * |N - q| := by
        rw [pow_succ', mul_assoc]

/-- Distance between bare winding N and fixed point q is bounded by (1 / (1 - a / C)) |N - step(N)|. -/
theorem bare_dist_fp {N a C q : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hq : step N a C q = q) :
    |N - q| ≤ (1 / (1 - a / C)) * |N - step N a C N| := by
  have ht := abs_sub_le N (step N a C N) q
  have hd := step_distance ha hC N N q
  rw [hq] at hd
  have hpos : 0 < 1 - a / C := by
    have : a / C < 1 := (div_lt_one hC).mpr haC
    linarith
  have hcomb : (1 - a / C) * |N - q| ≤ |N - step N a C N| := by
    calc
      (1 - a / C) * |N - q| = |N - q| - (a / C) * |N - q| := by ring
      _ ≤ (|N - step N a C N| + |step N a C N - q|) - (a / C) * |N - q| := by linarith [ht]
      _ ≤ (|N - step N a C N| + (a / C) * |N - q|) - (a / C) * |N - q| := by linarith [hd]
      _ = |N - step N a C N| := by ring
  rw [div_mul_eq_mul_div, one_mul]
  rw [mul_comm] at hcomb
  exact (le_div_iff₀ hpos).mpr hcomb

/-- Geometric error bound for the n-th iterate of the back-reaction series. -/
theorem picardSeq_error {N a C q : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hq : step N a C q = q) (n : ℕ) :
    |picardSeq N a C n - q| ≤ ((a / C)^n / (1 - a / C)) * |N - step N a C N| := by
  have hd := picardSeq_dist_fp ha hC hq n
  have hb := bare_dist_fp ha hC haC hq
  have hpow_nonneg : 0 ≤ (a / C)^n := pow_nonneg (div_nonneg ha hC.le) n
  calc
    |picardSeq N a C n - q| ≤ (a / C)^n * |N - q| := hd
    _ ≤ (a / C)^n * ((1 / (1 - a / C)) * |N - step N a C N|) :=
      mul_le_mul_of_nonneg_left hb hpow_nonneg
    _ = ((a / C)^n / (1 - a / C)) * |N - step N a C N| := by ring

/-- For n = 1, the back-reaction bound reproduces the first-step error of the frozen evaluation. -/
theorem picardSeq_one_error {N a C q : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hq : step N a C q = q) :
    |picardSeq N a C 1 - q| ≤ ((a / C) / (1 - a / C)) * |N - step N a C N| := by
  simpa only [pow_one] using picardSeq_error ha hC haC hq 1

/-- Rest-mass deviation of the n-th back-reacted state from the exact fixed point. -/
theorem picardSeq_mass_error {N a C q m₀ : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hm : 0 ≤ m₀) (hq : step N a C q = q) (n : ℕ) :
    abs (m₀ * abs (picardSeq N a C n) - m₀ * abs q) ≤
      m₀ * (((a / C)^n / (1 - a / C)) * |N - step N a C N|) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hm]
  calc
    m₀ * abs (abs (picardSeq N a C n) - abs q) ≤ m₀ * |picardSeq N a C n - q| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hm
    _ ≤ m₀ * (((a / C)^n / (1 - a / C)) * |N - step N a C N|) :=
      mul_le_mul_of_nonneg_left (picardSeq_error ha hC haC hq n) hm

/-- First-order back-reaction shift on the frozen state. -/
theorem first_backreaction_shift (N a C : ℝ) :
    picardSeq N a C 2 - picardSeq N a C 1 =
      step N a C (step N a C N) - step N a C N := rfl

/-- First-order back-reaction shift is bounded by (a / C) times the bare phase slip. -/
theorem first_backreaction_le {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (N : ℝ) :
    |picardSeq N a C 2 - picardSeq N a C 1| ≤ (a / C) * |step N a C N - N| := by
  have h := picardSeq_step_le ha hC N 1
  simpa only [pow_one] using h

/-- Step difference bounded by a * (C / N) for positive N. -/
theorem step_sub_bare_le {N a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hN : 0 < N) :
    |N - step N a C N| ≤ a * (C / N) := by
  rw [step_eq hC hN]
  have he : N - (N - a * arctan (C / N)) = a * arctan (C / N) := by ring
  rw [he, abs_mul, abs_of_nonneg ha]
  have hdiv_pos : 0 ≤ C / N := div_nonneg hC.le hN.le
  have harc_le : arctan (C / N) ≤ C / N := Real.arctan_le_self hdiv_pos
  have harc_pos : 0 ≤ arctan (C / N) := Real.arctan_nonneg.mpr hdiv_pos
  rw [abs_of_nonneg harc_pos]
  exact mul_le_mul_of_nonneg_left harc_le ha

/-- Asymptotic bound: the difference between the bare frozen state and the exact root
    decays at least as 1/N. -/
theorem frozen_asymptotic_bound {N a C q : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hN : 0 < N) (hq : step N a C q = q) :
    |picardSeq N a C 1 - q| ≤ (a^2 / (1 - a / C)) * (1 / N) := by
  have he := picardSeq_one_error ha hC haC hq
  have hsub := step_sub_bare_le ha hC hN
  have hpos : 0 ≤ (a / C) / (1 - a / C) := by
    have h1 : 0 ≤ a / C := div_nonneg ha hC.le
    have h2 : 0 < 1 - a / C := by
      have : a / C < 1 := (div_lt_one hC).mpr haC
      linarith
    exact div_nonneg h1 h2.le
  calc
    |picardSeq N a C 1 - q| ≤ ((a / C) / (1 - a / C)) * |N - step N a C N| := he
    _ ≤ ((a / C) / (1 - a / C)) * (a * (C / N)) :=
      mul_le_mul_of_nonneg_left hsub hpos
    _ = (a^2 / (1 - a / C)) * (1 / N) := by
      have : C ≠ 0 := hC.ne'
      field_simp

/-- Up quark first-order back-reaction shift is bounded by 1/8. -/
theorem up_first_backreaction_bound {q : ℝ}
    (hq : step 5 pinnedFactor 10 q = q) :
    |picardSeq 5 pinnedFactor 10 1 - q| < (1 / 8 : ℝ) := by
  rw [picardSeq_one, up_first_step]
  exact up_first_step_error hq

/-- Up quark mass difference between frozen state and exact self-consistent root is bounded by m₀ / 8. -/
theorem up_frozen_vs_root_mass {q m₀ : ℝ} (hm : 0 < m₀)
    (hq : step 5 pinnedFactor 10 q = q) :
    abs (m₀ * abs (picardSeq 5 pinnedFactor 10 1) - m₀ * abs q) < m₀ / 8 := by
  rw [picardSeq_one, up_first_step]
  exact up_mass_error hm hq

end YMEP.BackReaction
