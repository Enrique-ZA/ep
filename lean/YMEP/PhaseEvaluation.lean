import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import YMEP.StrandEquation
import YMEP.HelicityCompatibility

/-!
# Phase evaluation at bare versus spectral winding

Sources: Berger https://arxiv.org/html/2211.16149, §2.3;
Johnston https://arxiv.org/html/1905.12084, §III.1.
Fixed scatterer quantization retains the unknown wavenumber inside the phase.
The author's Particles4.md explicitly uses N_eff ≈ N before evaluating it.
Only the dimensionless scalar relation is compared here. The EP prescription
is unchanged; this file does not assert that this comparison operator is EP.
The contraction estimate is the Banach estimate, e.g.
https://www.numa.uni-linz.ac.at/Teaching/LVA/2010w/NuPDE/banach.pdf .
-/
namespace YMEP.PhaseEvaluation
open Real Set

/-- Continuous extension of the positive-wavenumber phase map. -/
noncomputable def step (N a C q : ℝ) : ℝ :=
  N - a * (π / 2) + a * arctan (q / C)

theorem step_eq {C q : ℝ} (hC : 0 < C) (hq : 0 < q) (N a : ℝ) :
    step N a C q = N - a * arctan (C / q) := by
  have h := Real.arctan_inv_of_pos (div_pos hq hC)
  rw [inv_div] at h
  unfold step
  rw [h]
  ring

theorem arctan_distance (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have hb : ∀ x ∈ (univ : Set ℝ), ‖deriv arctan x‖ ≤ (1 : ℝ) := by
    intro z _
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg z])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ (univ : Set ℝ)) => Real.differentiableAt_arctan z)
    hb convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem step_distance {a C : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (N x y : ℝ) :
    |step N a C x - step N a C y| ≤ (a / C) * |x - y| := by
  have he : step N a C x - step N a C y = a * (arctan (x / C) - arctan (y / C)) := by
    unfold step; ring
  rw [he, abs_mul, abs_of_nonneg ha]
  calc
    a * |arctan (x / C) - arctan (y / C)| ≤ a * |x / C - y / C| :=
      mul_le_mul_of_nonneg_left (arctan_distance _ _) ha
    _ = (a / C) * |x - y| := by rw [← sub_div, abs_div, abs_of_pos hC]; ring

theorem step_strictMono {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (N : ℝ) :
    StrictMono (step N a C) := by
  intro x y hxy
  unfold step
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (Real.arctan_strictMono ((div_lt_div_iff_of_pos_right hC).mpr hxy)) ha) _

/-- The frozen prescription is an evaluation at N, not an implicit spectral root. -/
theorem frozen_strict_bounds {N a C : ℝ} (hN : 0 < N) (ha : 0 < a) (hC : 0 < C) :
    N - a * (π / 2) < step N a C N ∧ step N a C N < N := by
  constructor
  · unfold step
    exact lt_add_of_pos_right _ (mul_pos ha (Real.arctan_pos.mpr (div_pos hN hC)))
  · rw [step_eq hC hN]
    exact sub_lt_self _ (mul_pos ha (Real.arctan_pos.mpr (div_pos hC hN)))

/-- Strict residual: re-evaluating the phase changes the frozen prediction. -/
theorem frozen_not_fixed {N a C : ℝ} (hN : 0 < N) (ha : 0 < a) (hC : 0 < C) :
    step N a C (step N a C N) < step N a C N :=
  step_strictMono ha hC N (frozen_strict_bounds hN ha hC).2

/-- Existence in the positive branch follows from the actual endpoint signs. -/
theorem root_exists {N a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hlower : 0 < N - a * (π / 2)) :
    ∃ q ∈ Icc (N - a * (π / 2)) N, step N a C q = q := by
  have hN : 0 < N := by have := mul_pos ha Real.pi_pos; nlinarith
  have horder : N - a * (π / 2) ≤ N := by
    have hp := mul_pos ha Real.pi_pos
    nlinarith
  have hc : Continuous (fun q => q - step N a C q) := by unfold step; fun_prop
  have hlo : (N - a * (π / 2)) - step N a C (N - a * (π / 2)) ≤ 0 := by
    have hp := mul_pos ha (Real.arctan_pos.mpr (div_pos hlower hC))
    unfold step; linarith
  have hhi : 0 ≤ N - step N a C N := by linarith [(frozen_strict_bounds hN ha hC).2]
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc horder hc.continuousOn ⟨hlo, hhi⟩
  exact ⟨q, hq, by linarith⟩

theorem root_unique {N a C x y : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hx : step N a C x = x) (hy : step N a C y = y) : x = y := by
  have hb := step_distance ha hC N x y
  rw [hx, hy] at hb
  have hL : a / C < 1 := (div_lt_one hC).mpr haC
  have hz := abs_nonneg (x - y)
  have he : |x - y| = 0 := by nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

/-- One phase evaluation has a derived error bound, not an assumed exactness. -/
theorem first_step_error {N a C q : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (haC : a < C)
    (hq : step N a C q = q) :
    |step N a C N - q| ≤ (a / C) / (1 - a / C) * |N - step N a C N| := by
  have hb := step_distance ha hC N N q
  rw [hq] at hb
  have ht := abs_sub_le N (step N a C N) q
  have hL : 0 ≤ a / C := div_nonneg ha hC.le
  have hlt : a / C < 1 := (div_lt_one hC).mpr haC
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < 1 - a / C)).mpr
  have hm := mul_le_mul_of_nonneg_left ht hL
  nlinarith

/-- The phase multiplier already used by EP, with no new fitted parameter. -/
noncomputable def pinnedFactor : ℝ :=
  (2 / π) * (1 + YMEP.AlphaParams.alpha * (10 + π))

theorem pinned_multiplier_bound :
    1 + YMEP.AlphaParams.alpha * (10 + π) < (9 / 8 : ℝ) := by
  have ha := YMEP.AlphaParams.alpha_bounds
  have ha0 : 0 < YMEP.AlphaParams.alpha := by linarith
  have ht := mul_pos ha0 (show 0 < 4 - π by linarith [Real.pi_lt_four])
  nlinarith

theorem pinnedFactor_bounds : 0 < pinnedFactor ∧ pinnedFactor < 1 := by
  have ha := YMEP.AlphaParams.alpha_bounds
  have ha0 : 0 < YMEP.AlphaParams.alpha := by linarith
  constructor
  · unfold pinnedFactor; positivity
  · unfold pinnedFactor
    rw [div_mul_eq_mul_div]
    apply (div_lt_one Real.pi_pos).mpr
    nlinarith [pinned_multiplier_bound, Real.pi_gt_three]

theorem pinnedFactor_normalization :
    pinnedFactor * (π / 2) = 1 + YMEP.AlphaParams.alpha * (10 + π) := by
  unfold pinnedFactor
  field_simp

theorem up_first_step : step 5 pinnedFactor 10 5 = 5 + YMEP.StrandEq.deltaPNv 5 := by
  rw [step_eq (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 5)]
  unfold pinnedFactor YMEP.StrandEq.deltaPNv YMEP.AlphaParams.deltaPN
  norm_num
  ring

/-- EP's actual frozen pinned branch is not the root of this implicit phase map. -/
theorem up_residual : step 5 pinnedFactor 10 (5 + YMEP.StrandEq.deltaPNv 5) <
    5 + YMEP.StrandEq.deltaPNv 5 := by
  rw [← up_first_step]
  exact frozen_not_fixed (by norm_num) pinnedFactor_bounds.1 (by norm_num)

/-- The comparison equation is solvable and unique in its positive branch. -/
theorem up_root_exists_unique :
    ∃! q : ℝ, q ∈ Icc (5 - pinnedFactor * (π / 2)) 5 ∧ step 5 pinnedFactor 10 q = q := by
  have hl : 0 < 5 - pinnedFactor * (π / 2) := by
    rw [pinnedFactor_normalization]
    linarith [pinned_multiplier_bound]
  obtain ⟨q, hq, he⟩ := root_exists pinnedFactor_bounds.1 (by norm_num : (0 : ℝ) < 10) hl
  refine ⟨q, ⟨hq, he⟩, ?_⟩
  intro y hy
  exact root_unique pinnedFactor_bounds.1.le (by norm_num)
    (by linarith [pinnedFactor_bounds.2]) hy.2 he

/-- A rational enclosure for the change caused by unfreezing the spectral phase.
This is an error certificate for the comparison map, not a new EP mass rule. -/
theorem up_first_step_error {q : ℝ} (hq : step 5 pinnedFactor 10 q = q) :
    |(5 + YMEP.StrandEq.deltaPNv 5) - q| < (1 / 8 : ℝ) := by
  have hb := first_step_error pinnedFactor_bounds.1.le
    (by norm_num : (0 : ℝ) < 10) (by linarith [pinnedFactor_bounds.2]) hq
  have hf := frozen_strict_bounds (by norm_num : (0 : ℝ) < 5)
    pinnedFactor_bounds.1 (by norm_num : (0 : ℝ) < 10)
  have hBpos : 0 < |5 - step 5 pinnedFactor 10 5| := by
    rw [abs_of_pos (by linarith : 0 < 5 - step 5 pinnedFactor 10 5)]
    linarith
  have hB : |5 - step 5 pinnedFactor 10 5| < (9 / 8 : ℝ) := by
    rw [abs_of_pos (by linarith : 0 < 5 - step 5 pinnedFactor 10 5)]
    have hh := pinnedFactor_normalization
    linarith [pinned_multiplier_bound]
  have hL : pinnedFactor / 10 < (1 / 10 : ℝ) := by linarith [pinnedFactor_bounds.2]
  have hratio : (pinnedFactor / 10) / (1 - pinnedFactor / 10) < (1 / 9 : ℝ) := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - pinnedFactor / 10)).mpr
    linarith
  rw [← up_first_step]
  calc
    |step 5 pinnedFactor 10 5 - q| ≤ _ := hb
    _ < (1 / 9 : ℝ) * |5 - step 5 pinnedFactor 10 5| :=
      mul_lt_mul_of_pos_right hratio hBpos
    _ < (1 / 9 : ℝ) * (9 / 8) := mul_lt_mul_of_pos_left hB (by norm_num)
    _ = (1 / 8 : ℝ) := by norm_num

/-- The wavenumber certificate transports to the positive rest-mass modulus. -/
theorem up_mass_error {q m₀ : ℝ} (hm : 0 < m₀) (hq : step 5 pinnedFactor 10 q = q) :
    abs (m₀ * abs (5 + YMEP.StrandEq.deltaPNv 5) - m₀ * abs q) < m₀ / 8 := by
  rw [← mul_sub, abs_mul, abs_of_pos hm]
  calc
    m₀ * abs (abs (5 + YMEP.StrandEq.deltaPNv 5) - abs q) ≤
        m₀ * |(5 + YMEP.StrandEq.deltaPNv 5) - q| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hm.le
    _ < m₀ * (1 / 8) := mul_lt_mul_of_pos_left (up_first_step_error hq) hm
    _ = m₀ / 8 := by ring

end YMEP.PhaseEvaluation
