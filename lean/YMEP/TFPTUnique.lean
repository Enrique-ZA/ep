import YMEP.TFPTClosure

/-!
# YMEP.TFPTUnique — uniqueness of the positive root of the TFPT closure (Lemma 1 of the cited paper), proved in Lean

`F(α) = α³ − 2c₃³α² + K ln φ_seam(α)`, `K = 8 b₁ c₃⁶ = 32.8 c₃⁶`.
* for `0 < α ≤ 2c₃³`: `α²(α − 2c₃³) ≤ 0` and `ln φ_seam < 0`, hence `F < 0`;
* for `α ≥ 2c₃³`: `F'(α) = α(3α − 4c₃³) + K φ'/φ ≥ 4c₃⁶ − K |φ'|/φ > 0`, because `|φ'|/φ ≤ 0.11` (`q < 10⁻³`, `φ ≥ φ_base`) and `4 > 32.8 · 0.11`.
Hence `F` has at most one positive root; with `exists_F_root` it has exactly one.

Statements proved: `F_neg_small`, `F_deriv_pos`, `F_strictMonoOn`, `F_root_unique`, `F_root_exists_unique`.
-/

namespace YMEP.TFPT

open Real

theorem dtop_lt_milli : dtop < 1 / 1000 := by
  unfold dtop
  have p := Real.pi_gt_d2
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have : (3.14 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ p (by norm_num) (by norm_num)
  nlinarith

theorem qf_le {a : ℝ} (ha : 0 ≤ a) : qf a ≤ dtop := by
  unfold qf
  have h1 : Real.exp (-2 * a) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  nlinarith [dtop_pos]

theorem qf_lt_milli {a : ℝ} (ha : 0 ≤ a) : qf a < 1 / 1000 := lt_of_le_of_lt (qf_le ha) dtop_lt_milli

/-- `(1 − q)^{−5/4} ≤ 2` for `0 ≤ q < 1/1000`. -/
theorem T_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1 / 1000) : (1 - q) ^ (-(5 / 4) : ℝ) ≤ 2 := by
  have hb : 0 < 1 - q := by linarith
  have hb1 : 1 - q ≤ 1 := by linarith
  have e1 : (1 - q) ^ (-(5 / 4) : ℝ) ≤ (1 - q) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num)
  have e2 : (1 - q) ^ (-2 : ℝ) = ((1 - q) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hb.le]; norm_cast
  rw [e2] at e1
  refine le_trans e1 ?_
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith

/-- `(1 − q)^{−9/4} ≤ 2` for `0 ≤ q < 1/1000`. -/
theorem U_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1 / 1000) : (1 - q) ^ (-(9 / 4) : ℝ) ≤ 2 := by
  have hb : 0 < 1 - q := by linarith
  have hb1 : 1 - q ≤ 1 := by linarith
  have e1 : (1 - q) ^ (-(9 / 4) : ℝ) ≤ (1 - q) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num)
  have e2 : (1 - q) ^ (-3 : ℝ) = ((1 - q) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hb.le]; norm_cast
  rw [e2] at e1
  refine le_trans e1 ?_
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg q, mul_nonneg h0 h0]

theorem hasDerivAt_qf (a : ℝ) : HasDerivAt qf (-2 * qf a) a := by
  have h1 : HasDerivAt (fun x : ℝ => -2 * x) (-2) a := by simpa using (hasDerivAt_id a).const_mul (-2)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * a) * -2) a := h1.exp
  have h3 : HasDerivAt (fun x : ℝ => dtop * Real.exp (-2 * x)) (dtop * (Real.exp (-2 * a) * -2)) a := h2.const_mul dtop
  have e : qf = fun x : ℝ => dtop * Real.exp (-2 * x) := by funext x; rfl
  rw [e]
  convert h3 using 1
  ring

/-- derivative of `φ_seam` for `a ≥ 0`. -/
noncomputable def dphi (a : ℝ) : ℝ :=
  (-2 * qf a) * (1 - qf a) ^ (-(5 / 4) : ℝ) + qf a * ((2 * qf a) * (-(5 / 4)) * (1 - qf a) ^ (-(5 / 4) - 1 : ℝ))

theorem hasDerivAt_phiSeam {a : ℝ} (ha : 0 ≤ a) : HasDerivAt phiSeam (dphi a) a := by
  have hq := hasDerivAt_qf a
  have hb : HasDerivAt (fun x => 1 - qf x) (2 * qf a) a := by
    have := (hasDerivAt_const a (1 : ℝ)).sub hq
    convert this using 1; ring
  have hne : (1 - qf a) ≠ 0 := by have := qf_lt ha; intro h; linarith
  have hr : HasDerivAt (fun x => (1 - qf x) ^ (-(5 / 4) : ℝ)) (2 * qf a * (-(5 / 4)) * (1 - qf a) ^ (-(5 / 4) - 1 : ℝ)) a :=
    hb.rpow_const (Or.inl hne)
  have h := hq.mul hr
  have h2 := h.const_add phiBase
  have e : phiSeam = fun x => phiBase + qf x * (1 - qf x) ^ (-(5 / 4) : ℝ) := by funext x; rfl
  rw [e]
  convert h2 using 1
  unfold dphi
  ring

theorem dphi_bounds {a : ℝ} (ha : 0 ≤ a) : dphi a ≤ 0 ∧ -dphi a ≤ 4.01 * dtop := by
  have hq := qf_pos a
  have hq1 := qf_lt_milli ha
  have hqd := qf_le ha
  have hT := T_le hq.le hq1
  have hU : (1 - qf a) ^ (-(5 / 4) - 1 : ℝ) ≤ 2 := by
    have : (-(5 / 4) - 1 : ℝ) = -(9 / 4) := by norm_num
    rw [this]; exact U_le hq.le hq1
  have hT0 : 0 < (1 - qf a) ^ (-(5 / 4) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hU0 : 0 < (1 - qf a) ^ (-(5 / 4) - 1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  unfold dphi
  constructor
  · nlinarith [mul_pos hq hT0, mul_pos (mul_pos hq hq) hU0]
  · nlinarith [mul_pos hq hT0, mul_pos (mul_pos hq hq) hU0, mul_le_mul_of_nonneg_left hT hq.le,
      mul_le_mul_of_nonneg_left hU (mul_pos hq hq).le, dtop_pos]

/-- `F` written with `ln φ_seam`. -/
theorem F_eq (a : ℝ) : F a = a ^ 3 - 2 * c3 ^ 3 * a ^ 2 + 8 * b1 * c3 ^ 6 * Real.log (phiSeam a) := by
  unfold F
  rw [one_div, Real.log_inv]
  ring

theorem K_pos : 0 < 8 * b1 * c3 ^ 6 := by
  have := c3_pos
  unfold b1; positivity

theorem K_eq : 8 * b1 * c3 ^ 6 = 32.8 * c3 ^ 6 := by
  unfold b1; ring

theorem phiSeam_ge {a : ℝ} (ha : 0 ≤ a) : phiBase ≤ phiSeam a := by
  unfold phiSeam
  have hq := qf_pos a
  have hq1 := qf_lt ha
  have : 0 < (1 - qf a) ^ (-(5 / 4) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  nlinarith [mul_pos hq this]

theorem phiSeam_lt_one {a : ℝ} (ha : 0 ≤ a) : phiSeam a < 1 := by
  unfold phiSeam
  have hq := qf_pos a
  have hq1 := qf_lt_milli ha
  have hT := T_le hq.le hq1
  have hb : phiBase < 1 / 10 := by
    unfold phiBase
    have := Real.pi_gt_three
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hT hq.le]

theorem F_neg_small {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 2 * c3 ^ 3) : F a < 0 := by
  rw [F_eq]
  have hp := phiSeam_pos h0.le
  have hl : Real.log (phiSeam a) < 0 := Real.log_neg hp (phiSeam_lt_one h0.le)
  have hK := K_pos
  have hcub : a ^ 3 - 2 * c3 ^ 3 * a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1)]
  nlinarith [mul_neg_of_pos_of_neg hK hl]

theorem hasDerivAt_F {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt F (3 * a ^ 2 - 4 * c3 ^ 3 * a + 8 * b1 * c3 ^ 6 * (dphi a / phiSeam a)) a := by
  have hp := phiSeam_pos ha
  have hphi := hasDerivAt_phiSeam ha
  have hlog := hphi.log hp.ne'
  have hpoly : HasDerivAt (fun x : ℝ => x ^ 3 - 2 * c3 ^ 3 * x ^ 2) (3 * a ^ 2 - 4 * c3 ^ 3 * a) a := by
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * a ^ 2) a := by simpa using hasDerivAt_pow 3 a
    have h2 : HasDerivAt (fun x : ℝ => 2 * c3 ^ 3 * x ^ 2) (2 * c3 ^ 3 * (2 * a)) a := by
      simpa using (hasDerivAt_pow 2 a).const_mul (2 * c3 ^ 3)
    have := h3.sub h2
    convert this using 1; ring
  have h := hpoly.add (hlog.const_mul (8 * b1 * c3 ^ 6))
  have e : F = fun x => (x ^ 3 - 2 * c3 ^ 3 * x ^ 2) + 8 * b1 * c3 ^ 6 * Real.log (phiSeam x) := by
    funext x; exact F_eq x
  rw [e]
  exact h

theorem F_deriv_pos {a : ℝ} (ha : 2 * c3 ^ 3 ≤ a) :
    0 < 3 * a ^ 2 - 4 * c3 ^ 3 * a + 8 * b1 * c3 ^ 6 * (dphi a / phiSeam a) := by
  have hc := c3_pos
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  obtain ⟨hd1, hd2⟩ := dphi_bounds ha0
  have hp := phiSeam_pos ha0
  have hpb := phiSeam_ge ha0
  have hb0 : 0 < phiBase := by unfold phiBase; have := Real.pi_pos; positivity
  have hpi0 : 0 < π := Real.pi_pos
  -- |dphi|/phi ≤ 4.01 dtop / phiBase ≤ 0.11
  have hratio : -(dphi a / phiSeam a) ≤ 0.11 := by
    have h1 : -(dphi a) / phiSeam a ≤ 4.01 * dtop / phiBase := by
      rw [div_le_div_iff₀ hp hb0]
      nlinarith [dtop_pos, mul_le_mul hd2 hpb hb0.le (by linarith [dtop_pos])]
    have h2 : 4.01 * dtop / phiBase ≤ 0.11 := by
      have hπ := Real.pi_gt_three
      have e : 4.01 * dtop / phiBase = 4.01 * 18 / (256 * π ^ 3) := by
        unfold dtop phiBase
        field_simp
        ring
      have hp3 : 0 < π ^ 3 := pow_pos hpi0 3
      rw [e, div_le_iff₀ (by positivity)]
      have h27 : (3 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ hπ (by norm_num) (by norm_num)
      nlinarith
    have : -(dphi a / phiSeam a) = -(dphi a) / phiSeam a := by ring
    linarith
  have hK : 8 * b1 * c3 ^ 6 = 32.8 * c3 ^ 6 := K_eq
  have hpoly : 4 * c3 ^ 6 ≤ 3 * a ^ 2 - 4 * c3 ^ 3 * a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha), mul_pos hc hc, pow_pos hc 3,
      mul_nonneg (pow_pos hc 3).le (sub_nonneg.mpr ha)]
  have hc6 : 0 < c3 ^ 6 := pow_pos hc 6
  rw [hK]
  nlinarith [mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ 32.8 * c3 ^ 6)]

theorem F_strictMonoOn : StrictMonoOn F (Set.Ici (2 * c3 ^ 3)) := by
  have hc := c3_pos
  have hd : ∀ x ∈ Set.Ici (2 * c3 ^ 3), HasDerivAt F (3 * x ^ 2 - 4 * c3 ^ 3 * x + 8 * b1 * c3 ^ 6 * (dphi x / phiSeam x)) x :=
    fun x hx => hasDerivAt_F (le_trans (by positivity) hx)
  have hcont : ContinuousOn F (Set.Ici (2 * c3 ^ 3)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont
  intro x hx
  rw [interior_Ici] at hx
  have hx' : 2 * c3 ^ 3 ≤ x := le_of_lt hx
  rw [(hd x hx').deriv]
  exact F_deriv_pos hx'

/-- at most one positive root. -/
theorem F_root_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hFa : F a = 0) (hFb : F b = 0) : a = b := by
  have hc := c3_pos
  have ha2 : 2 * c3 ^ 3 ≤ a := by
    by_contra h; push Not at h
    have := F_neg_small ha h.le; linarith
  have hb2 : 2 * c3 ^ 3 ≤ b := by
    by_contra h; push Not at h
    have := F_neg_small hb h.le; linarith
  exact F_strictMonoOn.injOn ha2 hb2 (by rw [hFa, hFb])

/-- exactly one positive root, with `α⁻¹ ∈ [137.03599915, 137.03599925]`. -/
theorem F_root_exists_unique : ∃! a : ℝ, 0 < a ∧ F a = 0 ∧ 137.03599915 ≤ 1 / a ∧ 1 / a ≤ 137.03599925 := by
  obtain ⟨a, hF, h1, h2⟩ := exists_F_root
  have ha : 0 < a := by
    have : 0 < 1 / a := by linarith
    exact one_div_pos.mp this
  refine ⟨a, ⟨ha, hF, h1, h2⟩, ?_⟩
  rintro b ⟨hb, hFb, _, _⟩
  exact F_root_unique hb ha hFb hF

end YMEP.TFPT
