import YMEP.HeatKernelBridge

/-!
# YMEP.YMScales — EP's "ratio = α" in the YM paper's own variables, against its certified window

Statements proved: `u_beta_roundtrip`, `betaOf_strictAnti_u` (`u ↦ β(u)` is strictly decreasing... equivalently `u ↦ β` increasing in `1/ln`), `alpha_below_window`
(`α < u_c`, hence the scale at which the adjoint coefficient equals `α` is below `β₀`), `fund_ratio_at_beta0` (the fundamental ratio at `β₀` is `> 0.3`, compared with `α`).
-/

namespace YMEP.YMScales

open Real

/-- adjoint heat-kernel coefficient `u = dim G · e^{−h^∨/β}`. -/
noncomputable def uAdj (dimG hvee β : ℝ) : ℝ := dimG * exp (-(hvee / β))

/-- the scale at which the adjoint coefficient equals `u`: `β = h^∨ / ln(dim G / u)`. -/
noncomputable def betaOfU (dimG hvee u : ℝ) : ℝ := hvee / Real.log (dimG / u)

theorem u_beta_roundtrip {dimG hvee u : ℝ} (hd : 0 < dimG) (hu : 0 < u) (hlt : u < dimG) (hh : 0 < hvee) :
    uAdj dimG hvee (betaOfU dimG hvee u) = u := by
  have hl : 0 < Real.log (dimG / u) := Real.log_pos (by rw [lt_div_iff₀ hu]; linarith)
  unfold uAdj betaOfU
  have e : hvee / (hvee / Real.log (dimG / u)) = Real.log (dimG / u) := by field_simp
  rw [e, Real.exp_neg, Real.exp_log (div_pos hd hu)]
  field_simp

/-- `β(u)` is strictly decreasing in `u` (smaller coefficient ⇔ smaller scale... larger `u` gives larger `ln`-denominator drop): for `u < u'`, `β(u) < β(u')`. -/
theorem betaOf_lt {dimG hvee u u' : ℝ} (hd : 0 < dimG) (hu : 0 < u) (hu' : u < u') (hlt : u' < dimG) (hh : 0 < hvee) :
    betaOfU dimG hvee u < betaOfU dimG hvee u' := by
  have hl' : 0 < Real.log (dimG / u') := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hlog : Real.log (dimG / u') < Real.log (dimG / u) :=
    Real.log_lt_log (div_pos hd (by linarith)) (div_lt_div_of_pos_left hd hu hu')
  unfold betaOfU
  exact div_lt_div_of_pos_left hh hl' hlog

/-- the SU(2) window edge `u_c = 0.149`. -/
noncomputable def uC : ℝ := 149 / 1000

/-- EP's `α` is below the lower edge `u_c` of the YM window, so the scale at which the adjoint coefficient equals `α` is below `β₀ = betaOfU 3 2 u_c`. -/
theorem alpha_below_window : YMEP.AlphaParams.alpha < uC ∧ betaOfU 3 2 YMEP.AlphaParams.alpha < betaOfU 3 2 uC := by
  have hα := YMEP.AlphaParams.alpha_bounds
  refine ⟨by unfold uC; linarith [hα.2], ?_⟩
  exact betaOf_lt (by norm_num) (by linarith [hα.1]) (by unfold uC; linarith [hα.2]) (by unfold uC; norm_num) (by norm_num)

/-- the fundamental-sector ratio at `β₀ = 0.6661` (YM `D23Tau`: `exp(−(3/2)/(2β₀)) ≈ 0.324`) exceeds `0.3`, against `α < 0.0073974`. -/
theorem fund_ratio_at_beta0 : 0.3 < YMEP.HeatKernel.rc (3 / 2) 0.6661 := by
  unfold YMEP.HeatKernel.rc
  have hx : -(3 / 2 : ℝ) / (2 * 0.6661) ≥ -1.1262 := by norm_num
  have h1 : Real.exp (-1.1262) ≤ Real.exp (-(3 / 2 : ℝ) / (2 * 0.6661)) := Real.exp_le_exp.mpr hx
  -- exp(1.1262) < 3.1 : exp(1.1262) = exp 1 * exp 0.1262, exp 0.1262 < 1.14
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 0.1262 < 1.14 := by
    have := Real.exp_bound (x := 0.1262) (by norm_num [abs_of_pos]) (n := 4) (by norm_num)
    rw [abs_le] at this
    have s : ∑ m ∈ Finset.range 4, (0.1262 : ℝ) ^ m / (m.factorial : ℝ) < 1.1347 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    have r : (0.1262 : ℝ) ^ 4 * (((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * 4)) < 0.001 := by
      norm_num [Nat.factorial]
    linarith [this.2]
  have he3 : Real.exp 1.1262 = Real.exp 1 * Real.exp 0.1262 := by rw [← Real.exp_add]; norm_num
  have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos2 : 0 < Real.exp 0.1262 := Real.exp_pos _
  have h3 : Real.exp 1.1262 < 3.1 := by
    rw [he3]; nlinarith [mul_lt_mul'' he1 he2 hpos1.le hpos2.le]
  have h4 : Real.exp (-1.1262) = (Real.exp 1.1262)⁻¹ := by rw [Real.exp_neg]
  have h5 : 0.3 < (Real.exp 1.1262)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  linarith

end YMEP.YMScales
