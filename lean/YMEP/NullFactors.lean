import YMEP.CovPhysical

/-!
# YMEP.NullFactors — the null-calibrated Bayes factors of the fixed-integer rows, certified (D14)
-/

namespace YMEP.NullFactors

open Real YMEP.BR YMEP.StrandEq YMEP.Strand YMEP.CovPhys

/-- fixed-integer Bayes factor against the uniform cell null. -/
noncomputable def bfFix (d σ z : ℝ) : ℝ := d / (Real.sqrt (2 * π) * σ) * Real.exp (-(z ^ 2) / 2)

theorem sqrt2pi_bounds : 2.5066 ≤ Real.sqrt (2 * π) ∧ Real.sqrt (2 * π) ≤ 2.5067 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith
  · rw [Real.sqrt_le_iff]; constructor <;> nlinarith

theorem bf_bounds {d σ z dl du sl su zb : ℝ} (hdl : 0 < dl) (hd : dl ≤ d ∧ d ≤ du) (hσ : sl ≤ σ ∧ σ ≤ su)
    (hsl : 0 < sl) (hz : |z| ≤ zb) (hzb : zb ≤ 1) :
    dl / (2.5067 * su) * (1 - zb ^ 2 / 2) ≤ bfFix d σ z ∧ bfFix d σ z ≤ du / (2.5066 * sl) := by
  obtain ⟨c1, c2⟩ := sqrt2pi_bounds
  have hσpos : 0 < σ := lt_of_lt_of_le hsl hσ.1
  have hS : 0 < Real.sqrt (2 * π) := by linarith
  have hsu : 0 < su := lt_of_lt_of_le hσpos hσ.2
  have hz2 : z ^ 2 ≤ zb ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hzb0 : 0 ≤ zb := le_trans (abs_nonneg z) hz
  have hE1 : 1 - zb ^ 2 / 2 ≤ Real.exp (-(z ^ 2) / 2) := by
    have := Real.add_one_le_exp (-(z ^ 2) / 2)
    nlinarith
  have hE2 : Real.exp (-(z ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]
  have hA1 : dl / (2.5067 * su) ≤ d / (Real.sqrt (2 * π) * σ) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hsu) (mul_pos hS hσpos)]
    have : Real.sqrt (2 * π) * σ ≤ 2.5067 * su := mul_le_mul c2 hσ.2 hσpos.le (by norm_num)
    nlinarith [hd.1]
  have hA2 : d / (Real.sqrt (2 * π) * σ) ≤ du / (2.5066 * sl) := by
    rw [div_le_div_iff₀ (mul_pos hS hσpos) (mul_pos (by norm_num) hsl)]
    have : 2.5066 * sl ≤ Real.sqrt (2 * π) * σ := mul_le_mul c1 hσ.1 hsl.le (by linarith)
    nlinarith [hd.2, hd.1]
  constructor
  · unfold bfFix
    exact mul_le_mul hA1 hE1 (by nlinarith) (div_nonneg (by linarith [hd.1]) (mul_pos hS hσpos).le)
  · unfold bfFix
    calc d / (Real.sqrt (2 * π) * σ) * Real.exp (-(z ^ 2) / 2) ≤ d / (Real.sqrt (2 * π) * σ) * 1 :=
          mul_le_mul_of_nonneg_left hE2 (div_nonneg (by linarith [hd.1]) (mul_pos hS hσpos).le)
      _ ≤ du / (2.5066 * sl) := by rw [mul_one]; exact hA2

theorem d_bounds : 1.020853 ≤ 2 * m0S ∧ 2 * m0S ≤ 1.0208534 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  constructor <;> linarith

/-- `σ_eff` of an ordinary row lies in `[sl, su]`. -/
theorem sigma_enc (uq Nq : ℚ) (sl su : ℝ) (_hu : 0 < uq) (hN : 0 ≤ Nq) (_hsl : 0 ≤ sl)
    (h1 : sl ^ 2 ≤ (uq : ℝ) ^ 2 + (1.12371e-5 * 0.5104265 * (Nq : ℝ)) ^ 2)
    (h2 : (uq : ℝ) ^ 2 + (1.12372e-5 * 0.5104267 * (Nq : ℝ)) ^ 2 ≤ su ^ 2) (hsu : 0 ≤ su) :
    sl ≤ sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ) ∧ sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ) ≤ su := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  have hN' : (0 : ℝ) ≤ (Nq : ℝ) := by exact_mod_cast hN
  have hm0 : 0 < m0S := by linarith
  have hq : 0 < (relQ : ℝ) := by linarith
  have hv1 : 1.12371e-5 * 0.5104265 * (Nq : ℝ) ≤ (relQ * m0S) * (Nq : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul q1.le p1.le (by norm_num) hq.le) hN'
  have hv2 : (relQ * m0S) * (Nq : ℝ) ≤ 1.12372e-5 * 0.5104267 * (Nq : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul q2.le p2.le hm0.le (by norm_num)) hN'
  have hv0 : 0 ≤ 1.12371e-5 * 0.5104265 * (Nq : ℝ) := by positivity
  unfold sigmaEff
  constructor
  · apply Real.le_sqrt_of_sq_le
    have : (1.12371e-5 * 0.5104265 * (Nq : ℝ)) ^ 2 ≤ ((relQ * m0S) * (Nq : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hv0 hv1 2
    linarith
  · rw [Real.sqrt_le_iff]
    refine ⟨hsu, ?_⟩
    have : ((relQ * m0S) * (Nq : ℝ)) ^ 2 ≤ (1.12372e-5 * 0.5104267 * (Nq : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_trans hv0 hv1) hv2 2
    linarith

theorem bf_row {m meas : ℝ} (uq Nq zq : ℚ) (sl su zb Bl Bu : ℝ) (hu : 0 < uq) (hN : 0 ≤ Nq) (hsl : 0 < sl)
    (h1 : sl ^ 2 ≤ (uq : ℝ) ^ 2 + (1.12371e-5 * 0.5104265 * (Nq : ℝ)) ^ 2)
    (h2 : (uq : ℝ) ^ 2 + (1.12372e-5 * 0.5104267 * (Nq : ℝ)) ^ 2 ≤ su ^ 2) (hsu : 0 ≤ su)
    (hzb : |(zq : ℝ)| + 5e-4 ≤ zb) (hzb1 : zb ≤ 1)
    (hBl : Bl ≤ 1.020853 / (2.5067 * su) * (1 - zb ^ 2 / 2)) (hBu : 1.0208534 / (2.5066 * sl) ≤ Bu)
    (hz : |(m - meas) / sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ) - (zq : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ)) :
    Bl ≤ bfFix (2 * m0S) (sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ)) ((m - meas) / sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ)) ∧
      bfFix (2 * m0S) (sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ)) ((m - meas) / sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ)) ≤ Bu := by
  obtain ⟨s1, s2⟩ := sigma_enc uq Nq sl su hu hN hsl.le h1 h2 hsu
  have h5 : ((5 / 10 ^ 4 : ℚ) : ℝ) = 5e-4 := by push_cast; norm_num
  rw [h5] at hz
  have hzabs : |(m - meas) / sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ)| ≤ zb := by
    have := abs_sub_abs_le_abs_sub ((m - meas) / sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ)) (zq : ℝ)
    linarith
  obtain ⟨dl, du⟩ := d_bounds
  have hb := bf_bounds (d := 2 * m0S) (dl := 1.020853) (du := 1.0208534) (by norm_num) ⟨dl, du⟩ ⟨s1, s2⟩ hsl hzabs hzb1
  constructor
  · exact le_trans hBl hb.1
  · exact le_trans hb.2 hBu

/-! ### the five informative rows -/

noncomputable def bfMu : ℝ := bfFix (2 * m0S) (sigmaEff (((24 / 10 ^ 7 : ℚ)) : ℝ) (relQ * m0S) ((207 : ℚ) : ℝ))
  ((massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / sigmaEff (((24 / 10 ^ 7 : ℚ)) : ℝ) (relQ * m0S) ((207 : ℚ) : ℝ))
noncomputable def bfTau : ℝ := bfFix (2 * m0S) (sigmaEff (((9 / 100 : ℚ)) : ℝ) (relQ * m0S) ((3481 : ℚ) : ℝ))
  ((massV m0S false 3481 .fermion - ((177693 / 100 : ℚ) : ℝ)) / sigmaEff (((9 / 100 : ℚ)) : ℝ) (relQ * m0S) ((3481 : ℚ) : ℝ))
noncomputable def bfU : ℝ := bfFix (2 * m0S) (sigmaEff (((7 / 100 : ℚ)) : ℝ) (relQ * m0S) ((5 : ℚ) : ℝ))
  ((massV m0S false 5 .fermion - ((216 / 100 : ℚ) : ℝ)) / sigmaEff (((7 / 100 : ℚ)) : ℝ) (relQ * m0S) ((5 : ℚ) : ℝ))
noncomputable def bfD : ℝ := bfFix (2 * m0S) (sigmaEff (((7 / 100 : ℚ)) : ℝ) (relQ * m0S) ((9 : ℚ) : ℝ))
  ((massV m0S false 9 .fermion - ((470 / 100 : ℚ) : ℝ)) / sigmaEff (((7 / 100 : ℚ)) : ℝ) (relQ * m0S) ((9 : ℚ) : ℝ))

theorem bf_mu : 342.4 ≤ bfMu ∧ bfMu ≤ 343.1 :=
  bf_row (24 / 10 ^ 7) 207 (-56 / 1000) 0.00118729 0.00118731 0.0565 342.4 343.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    YMEP.BR.muon_z

theorem bf_tau : 4.417 ≤ bfTau ∧ bfTau ≤ 4.419 :=
  bf_row (9 / 100) 3481 (11 / 1000) 0.092188 0.092189 0.0115 4.417 4.419 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    YMEP.BR.tau_z

theorem bf_u : 5.815 ≤ bfU ∧ bfU ≤ 5.819 :=
  bf_row (7 / 100) 5 (-30 / 1000) 0.07 0.0700001 0.0305 5.815 5.819 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    YMEP.BR.up_z

theorem bf_d : 5.811 ≤ bfD ∧ bfD ≤ 5.819 :=
  bf_row (7 / 100) 9 (45 / 1000) 0.07 0.07000002 0.0455 5.811 5.819 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    YMEP.BR.down_z

/-! ### the electron -/

theorem alpha_ratio_bounds : 1.348e-6 ≤ YMEP.AlphaParams.alpha ^ 2 / (4 * π ^ 2) ∧
    YMEP.AlphaParams.alpha ^ 2 / (4 * π ^ 2) ≤ 1.349e-6 := by
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  have hα : 0 < YMEP.AlphaParams.alpha := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem sth_bounds : 6.8805e-7 ≤ sth ∧ sth ≤ 6.8857e-7 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨r1, r2⟩ := alpha_ratio_bounds
  have hsth : sth = YMEP.AlphaParams.alpha ^ 2 / (4 * π ^ 2) * m0S := by
    unfold sth YMEP.AlphaParams.sigmaTh; rw [div_pow]; ring
  rw [hsth]
  constructor <;> nlinarith

theorem sigma_e_enc : 5.776e-6 ≤ sigmaEffE unc0 (relQ * m0S) 1 sth ∧ sigmaEffE unc0 (relQ * m0S) 1 sth ≤ 5.778e-6 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  obtain ⟨s1, s2⟩ := sth_bounds
  have hm0 : 0 < m0S := by linarith
  have hq : 0 < (relQ : ℝ) := by linarith
  have hv1 : 5.7357e-6 ≤ (relQ : ℝ) * m0S := by nlinarith
  have hv2 : (relQ : ℝ) * m0S ≤ 5.7358e-6 := by nlinarith
  have hu : unc0 = 1.5e-10 := unc0_val
  unfold sigmaEffE
  rw [mul_one]
  have v1 : (5.7357e-6) ^ 2 ≤ ((relQ : ℝ) * m0S) ^ 2 := pow_le_pow_left₀ (by norm_num) hv1 2
  have v2 : ((relQ : ℝ) * m0S) ^ 2 ≤ (5.7358e-6) ^ 2 := pow_le_pow_left₀ (by positivity) hv2 2
  have t1 : (6.8805e-7) ^ 2 ≤ sth ^ 2 := pow_le_pow_left₀ (by norm_num) s1 2
  have t2 : sth ^ 2 ≤ (6.8857e-7) ^ 2 := pow_le_pow_left₀ (by linarith) s2 2
  have u2 : unc0 ^ 2 ≤ (1.5e-10) ^ 2 := by rw [hu]
  have u0 : 0 ≤ unc0 ^ 2 := sq_nonneg _
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num at v1 t1 ⊢; linarith
  · rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num at v2 t2 u2 ⊢; linarith

noncomputable def bfE : ℝ := bfFix (2 * m0S) (sigmaEffE unc0 (relQ * m0S) 1 sth)
  ((massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sigmaEffE unc0 (relQ * m0S) 1 sth)

theorem bf_e : 7.01e4 ≤ bfE ∧ bfE ≤ 7.06e4 := by
  obtain ⟨s1, s2⟩ := sigma_e_enc
  have hz : |(massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sigmaEffE unc0 (relQ * m0S) 1 sth - (-0.098)| ≤ 5e-4 := by
    have := electron_z
    have e : (((-98 / 1000 : ℚ)) : ℝ) = -0.098 := by push_cast; norm_num
    have h5 : ((5 / 10 ^ 4 : ℚ) : ℝ) = 5e-4 := by push_cast; norm_num
    rw [e, h5] at this
    exact this
  have hzabs : |(massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sigmaEffE unc0 (relQ * m0S) 1 sth| ≤ 0.0985 := by
    have := abs_sub_abs_le_abs_sub ((massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sigmaEffE unc0 (relQ * m0S) 1 sth) (-0.098)
    have h98 : |(-0.098 : ℝ)| = 0.098 := by norm_num
    linarith
  obtain ⟨dl, du⟩ := d_bounds
  have hb := bf_bounds (d := 2 * m0S) (dl := 1.020853) (du := 1.0208534) (by norm_num) ⟨dl, du⟩ ⟨s1, s2⟩ (by norm_num) hzabs (by norm_num)
  unfold bfE
  constructor
  · refine le_trans ?_ hb.1; norm_num
  · refine le_trans hb.2 ?_; norm_num

/-! ### the product -/

theorem mb {a b a1 a2 b1 b2 : ℝ} (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha : a1 ≤ a ∧ a ≤ a2) (hb : b1 ≤ b ∧ b ≤ b2) :
    a1 * b1 ≤ a * b ∧ a * b ≤ a2 * b2 :=
  ⟨mul_le_mul ha.1 hb.1 hb1 (le_trans ha1 ha.1), mul_le_mul ha.2 hb.2 (le_trans hb1 hb.1) (le_trans (le_trans ha1 ha.1) ha.2)⟩

theorem bf_product : 3.58e9 ≤ bfE * bfMu * bfTau * bfU * bfD ∧ bfE * bfMu * bfTau * bfU * bfD ≤ 3.63e9 := by
  have h1 := mb (by norm_num) (by norm_num) bf_e bf_mu
  have h2 := mb (by norm_num) (by norm_num) h1 bf_tau
  have h3 := mb (by norm_num) (by norm_num) h2 bf_u
  have h4 := mb (by norm_num) (by norm_num) h3 bf_d
  constructor <;> norm_num at h4 ⊢ <;> linarith [h4.1, h4.2]

end YMEP.NullFactors
