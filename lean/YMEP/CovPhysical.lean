import YMEP.CovChi2
import YMEP.BallRows
import YMEP.HeavyCandidates

/-!
# YMEP.CovPhysical — the common-mode covariance `χ²` of the 13 certified rows, certified (D14)

Rows `(e, μ, τ, u, d, s, c, glueball, b, t, W, Z, H)`; `r_i = m_pred,i − m_meas,i` from the certified masses; `unc_i` the measurement uncertainty; `v_i = relQ·m₀·N_i` the common-mode amplitude
(`relQ = ½·δG/G`, the `m₀ ∝ √G` propagation of the CODATA uncertainty of `G`); `D_i = unc_i²` (electron `unc² + σ_th²`); normalised `r'_i = r_i/√D_i`, `ρ_i = v_i/√D_i`.
The certified `z_i = r_i/σ_eff,i` (`BallRows.*_z`, each within `5×10⁻⁴`) give `r'_i = z_i·√(1 + ρ_i²)`.
Result: `0.11 ≤ χ²_cov ≤ 0.16` (`cov_chi2_certified`), against the diagonal `Σ z² = 0.0176`.
-/

namespace YMEP.CovPhys

open Real YMEP.BR YMEP.StrandEq YMEP.Strand

theorem relQ_bounds : 1.12371e-5 < (relQ : ℝ) ∧ (relQ : ℝ) < 1.12372e-5 := by
  have : (relQ : ℝ) = ((1 / 2 * (15 / 10 ^ 16 / (667430 / 10 ^ 5 / 10 ^ 11)) : ℚ) : ℝ) := rfl
  rw [this]; push_cast
  constructor <;> norm_num

/-- an ordinary row: `(r/unc)² ≤ (|z_c| + 5e-4)²(1 + ρ̄²)` and `(v/unc)² ≤ ρ̄²`. -/
theorem rest_from_z {m meas unc N zc ρb : ℝ} (hu : 0 < unc) (hN : 0 ≤ N)
    (hρ : (relQ * m0S * N) / unc ≤ ρb)
    (hz : |(m - meas) / sigmaEff unc (relQ * m0S) N - zc| ≤ 5e-4) :
    ((m - meas) / unc) ^ 2 ≤ (|zc| + 5e-4) ^ 2 * (1 + ρb ^ 2) ∧ ((relQ * m0S * N) / unc) ^ 2 ≤ ρb ^ 2 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  have hm0 : 0 < m0S := by linarith
  have hq : 0 < (relQ : ℝ) := by linarith
  set v := (relQ : ℝ) * m0S * N with hv
  have hv0 : 0 ≤ v := by positivity
  have hσe : sigmaEff unc (relQ * m0S) N = Real.sqrt (unc ^ 2 + v ^ 2) := by
    unfold sigmaEff; rw [hv, mul_assoc]
  have hsq : (Real.sqrt (unc ^ 2 + v ^ 2)) ^ 2 = unc ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hσpos : 0 < Real.sqrt (unc ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hσe] at hz
  set σ := Real.sqrt (unc ^ 2 + v ^ 2) with hσ
  set z := (m - meas) / σ with hzdef
  have hr : m - meas = z * σ := by rw [hzdef]; field_simp
  have hρ0 : 0 ≤ v / unc := by positivity
  have hzabs : |z| ≤ |zc| + 5e-4 := by
    have := abs_sub_abs_le_abs_sub z zc
    linarith
  have key : ((m - meas) / unc) ^ 2 = z ^ 2 * (1 + (v / unc) ^ 2) := by
    rw [hr, div_pow, mul_pow, hsq]; field_simp
  constructor
  · rw [key]
    have h1 : z ^ 2 ≤ (|zc| + 5e-4) ^ 2 := by
      have := sq_abs z
      nlinarith [abs_nonneg z]
    have h2 : 1 + (v / unc) ^ 2 ≤ 1 + ρb ^ 2 := by
      have : (v / unc) ^ 2 ≤ ρb ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
      linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · exact pow_le_pow_left₀ hρ0 hρ 2

/-! ### the electron row -/

noncomputable def unc0 : ℝ := ((15 / 10 ^ 11 : ℚ) : ℝ)
noncomputable def sth : ℝ := YMEP.AlphaParams.sigmaTh YMEP.AlphaParams.alpha m0S
noncomputable def sD0 : ℝ := Real.sqrt (unc0 ^ 2 + sth ^ 2)

theorem unc0_val : unc0 = 1.5e-10 := by unfold unc0; push_cast; norm_num

theorem sth_pos : 0 < sth := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  unfold sth YMEP.AlphaParams.sigmaTh
  have : 0 < YMEP.AlphaParams.alpha := by linarith
  positivity

theorem sth_le_sD0 : sth ≤ sD0 := by
  unfold sD0
  calc sth = Real.sqrt (sth ^ 2) := (Real.sqrt_sq sth_pos.le).symm
    _ ≤ Real.sqrt (unc0 ^ 2 + sth ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg unc0])

theorem sD0_le : sD0 ≤ sth + unc0 := by
  unfold sD0
  rw [Real.sqrt_le_iff]
  have : 0 ≤ unc0 := by rw [unc0_val]; norm_num
  exact ⟨by linarith [sth_pos], by nlinarith [sth_pos]⟩

theorem rho_e_bounds : 8.32 ≤ (relQ * m0S * 1) / sD0 ∧ (relQ * m0S * 1) / sD0 ≤ 8.34 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have pi1 := Real.pi_gt_d4
  have pi2 := Real.pi_lt_d4
  have hm0 : 0 < m0S := by linarith
  have hs := sth_pos
  have hD : 0 < sD0 := lt_of_lt_of_le hs sth_le_sD0
  have hsth : sth = (YMEP.AlphaParams.alpha / (2 * π)) ^ 2 * m0S := rfl
  have hα : 0 < YMEP.AlphaParams.alpha := by linarith
  have hα2 : (YMEP.AlphaParams.alpha / (2 * π)) ^ 2 = YMEP.AlphaParams.alpha ^ 2 / (4 * π ^ 2) := by
    rw [div_pow]; ring
  constructor
  · rw [le_div_iff₀ hD]
    have h1 : 8.32 * (sth + unc0) ≤ relQ * m0S * 1 := by
      rw [hsth, hα2, unc0_val]
      have e : YMEP.AlphaParams.alpha ^ 2 / (4 * π ^ 2) ≤ 1.349e-6 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    nlinarith [sD0_le]
  · rw [div_le_iff₀ hD]
    have h1 : relQ * m0S * 1 ≤ 8.34 * sth := by
      rw [hsth, hα2]
      have e : 1.348e-6 ≤ YMEP.AlphaParams.alpha ^ 2 / (4 * π ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
    nlinarith [sth_le_sD0]

/-- the electron's normalised residual lies in `[−0.8323, −0.8141]`. -/
theorem r_e_bounds :
    -0.8323 ≤ (massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sD0 ∧
      (massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sD0 ≤ -0.8141 := by
  have hz := electron_z
  obtain ⟨ρ1, ρ2⟩ := rho_e_bounds
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  have hm0 : 0 < m0S := by linarith
  have hD : 0 < sD0 := lt_of_lt_of_le sth_pos sth_le_sD0
  set v := relQ * m0S * 1 with hv
  have hv0 : 0 < v := by rw [hv]; have : (0:ℝ) < relQ := by linarith
                         positivity
  have hσe : sigmaEffE unc0 (relQ * m0S) 1 sth = Real.sqrt (sD0 ^ 2 + v ^ 2) := by
    unfold sigmaEffE
    congr 1
    have : sD0 ^ 2 = unc0 ^ 2 + sth ^ 2 := Real.sq_sqrt (by positivity)
    rw [this, hv]; ring
  have hz' : |(massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sigmaEffE unc0 (relQ * m0S) 1 sth - (-0.098)| ≤ 5e-4 := by
    have := hz
    simp only [unc0, sth] at *
    push_cast at this ⊢
    norm_num at this ⊢
    exact this
  rw [hσe] at hz'
  set σ := Real.sqrt (sD0 ^ 2 + v ^ 2) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  set z := (massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / σ with hzd
  have hr : massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ) = z * σ := by rw [hzd]; field_simp
  have hzb : -0.0985 ≤ z ∧ z ≤ -0.0975 := by
    rw [abs_le] at hz'; constructor <;> linarith [hz'.1, hz'.2]
  have hκ2 : (σ / sD0) ^ 2 = 1 + (v / sD0) ^ 2 := by
    rw [div_pow, hσ, Real.sq_sqrt (by positivity)]; field_simp
  have hκ0 : 0 ≤ σ / sD0 := by positivity
  have hκb : 8.379 ≤ σ / sD0 ∧ σ / sD0 ≤ 8.4 := by
    have hlo : 8.32 ^ 2 ≤ (v / sD0) ^ 2 := pow_le_pow_left₀ (by norm_num) ρ1 2
    have hhi : (v / sD0) ^ 2 ≤ 8.34 ^ 2 := pow_le_pow_left₀ (by positivity) ρ2 2
    constructor <;> nlinarith
  have key : (massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sD0 = z * (σ / sD0) := by
    rw [hr]; field_simp
  rw [key]
  constructor <;> nlinarith [hzb.1, hzb.2, hκb.1, hκb.2]

/-! ### the muon row -/

theorem muon_row :
    494 ≤ (relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ) ∧
    -0.0566 ≤ (massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / (relQ * m0S * ((207 : ℚ) : ℝ)) ∧
    (massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / (relQ * m0S * ((207 : ℚ) : ℝ)) ≤ -0.0555 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  have hm0 : 0 < m0S := by linarith
  have hq : (0 : ℝ) < relQ := by linarith
  set unc : ℝ := ((24 / 10 ^ 7 : ℚ) : ℝ) with hunc
  have hunc' : unc = 2.4e-6 := by rw [hunc]; push_cast; norm_num
  set v : ℝ := relQ * m0S * ((207 : ℚ) : ℝ) with hv
  have hv207 : v = relQ * m0S * 207 := by rw [hv]; push_cast; ring
  have hv0 : 0 < v := by rw [hv207]; positivity
  have hρ : 494 ≤ v / unc := by
    rw [le_div_iff₀ (by rw [hunc']; norm_num), hv207, hunc']; nlinarith
  refine ⟨hρ, ?_⟩
  have hz := muon_z
  have hσe : sigmaEff unc (relQ * m0S) ((207 : ℚ) : ℝ) = Real.sqrt (unc ^ 2 + v ^ 2) := by
    unfold sigmaEff; rw [hv, mul_assoc]
  rw [← hunc, hσe] at hz
  set σ := Real.sqrt (unc ^ 2 + v ^ 2) with hσ
  have hsq : σ ^ 2 = unc ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  set z := (massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / σ with hzd
  have hr : massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ) = z * σ := by rw [hzd]; field_simp
  have hzb : -0.0565 ≤ z ∧ z ≤ -0.0555 := by
    have h2 : |z - ((-56 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) := hz
    push_cast at h2
    rw [abs_le] at h2; constructor <;> norm_num at h2 <;> linarith [h2.1, h2.2]
  have hσv1 : v ≤ σ := by
    rw [hσ]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg unc])
  have hσv2 : σ ≤ 1.00001 * v := by
    rw [hσ, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : unc ^ 2 ≤ 2e-5 * v ^ 2 := by
      have h1 : 494 * unc ≤ v := by
        have := hρ; rwa [le_div_iff₀ (by rw [hunc']; norm_num)] at this
      have h2 : (494 * unc) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by rw [hunc']; norm_num) h1 2
      have h3 : 494 ^ 2 * unc ^ 2 ≤ v ^ 2 := by simpa [mul_pow] using h2
      norm_num at h3
      have h4 := sq_nonneg unc
      linarith
    nlinarith
  rw [hr, mul_div_assoc]
  have e : σ / v = σ / v := rfl
  have hq1 : 1 ≤ σ / v := by rw [le_div_iff₀ hv0]; linarith
  have hq2 : σ / v ≤ 1.00001 := by rw [div_le_iff₀ hv0]; linarith
  constructor <;> nlinarith [hzb.1, hzb.2]

/-! ### ordinary rows -/

theorem rho_le {N u ρb : ℝ} (hu : 0 < u) (hN : 0 ≤ N) (h : 1.12372e-5 * 0.5104267 * N ≤ ρb * u) :
    (relQ * m0S * N) / u ≤ ρb := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  obtain ⟨q1, q2⟩ := relQ_bounds
  rw [div_le_iff₀ hu]
  have hm0 : 0 < m0S := by linarith
  have hq : 0 < (relQ : ℝ) := by linarith
  have h1 : (relQ : ℝ) * m0S ≤ 1.12372e-5 * 0.5104267 :=
    mul_le_mul q2.le p2.le hm0.le (by norm_num)
  calc (relQ : ℝ) * m0S * N ≤ 1.12372e-5 * 0.5104267 * N := mul_le_mul_of_nonneg_right h1 hN
    _ ≤ ρb * u := h

theorem rest_q {m meas : ℝ} (uq Nq zq : ℚ) (ρb zb : ℝ) (hu : 0 < uq) (hN : 0 ≤ Nq)
    (hρ : 1.12372e-5 * 0.5104267 * (Nq : ℝ) ≤ ρb * (uq : ℝ)) (hzb : |(zq : ℝ)| + 5e-4 ≤ zb)
    (hz : |(m - meas) / sigmaEff (uq : ℝ) (relQ * m0S) (Nq : ℝ) - (zq : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ)) :
    ((m - meas) / (uq : ℝ)) ^ 2 ≤ zb ^ 2 * (1 + ρb ^ 2) ∧ ((relQ * m0S * (Nq : ℝ)) / (uq : ℝ)) ^ 2 ≤ ρb ^ 2 := by
  have hu' : (0 : ℝ) < (uq : ℝ) := by exact_mod_cast hu
  have hN' : (0 : ℝ) ≤ (Nq : ℝ) := by exact_mod_cast hN
  have h5 : ((5 / 10 ^ 4 : ℚ) : ℝ) = 5e-4 := by push_cast; norm_num
  rw [h5] at hz
  obtain ⟨a, b⟩ := rest_from_z hu' hN' (rho_le hu' hN' hρ) hz
  have hρ0 : 0 ≤ ρb := by
    have : 0 ≤ (relQ * m0S * (Nq : ℝ)) / (uq : ℝ) := by
      obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
      obtain ⟨q1, q2⟩ := relQ_bounds
      have : 0 < (relQ : ℝ) := by linarith
      have : 0 < m0S := by linarith
      positivity
    exact le_trans this (rho_le hu' hN' hρ)
  refine ⟨le_trans a ?_, b⟩
  have h1 : (|(zq : ℝ)| + 5e-4) ^ 2 ≤ zb ^ 2 := pow_le_pow_left₀ (by positivity) hzb 2
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem row_tau : (((massV m0S false 3481 .fermion) - ((177693/100 : ℚ) : ℝ)) / ((9/100 : ℚ) : ℝ)) ^ 2 ≤ 0.0115 ^ 2 * (1 + 0.2219 ^ 2) ∧
    ((relQ * m0S * ((3481 : ℚ) : ℝ)) / ((9/100 : ℚ) : ℝ)) ^ 2 ≤ 0.2219 ^ 2 :=
  rest_q (9/100) (3481) (11/1000) 0.2219 0.0115 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.tau_z

theorem row_u : (((massV m0S false 5 .fermion) - ((216/100 : ℚ) : ℝ)) / ((7/100 : ℚ) : ℝ)) ^ 2 ≤ 0.0305 ^ 2 * (1 + 0.0005 ^ 2) ∧
    ((relQ * m0S * ((5 : ℚ) : ℝ)) / ((7/100 : ℚ) : ℝ)) ^ 2 ≤ 0.0005 ^ 2 :=
  rest_q (7/100) (5) (-30/1000) 0.0005 0.0305 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.up_z

theorem row_d : (((massV m0S false 9 .fermion) - ((470/100 : ℚ) : ℝ)) / ((7/100 : ℚ) : ℝ)) ^ 2 ≤ 0.0455 ^ 2 * (1 + 0.0008 ^ 2) ∧
    ((relQ * m0S * ((9 : ℚ) : ℝ)) / ((7/100 : ℚ) : ℝ)) ^ 2 ≤ 0.0008 ^ 2 :=
  rest_q (7/100) (9) (45/1000) 0.0008 0.0455 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.down_z

theorem row_s : (((massV m0S false 183 .fermion) - ((935/10 : ℚ) : ℝ)) / ((8/10 : ℚ) : ℝ)) ^ 2 ≤ 0.0215 ^ 2 * (1 + 0.0014 ^ 2) ∧
    ((relQ * m0S * ((183 : ℚ) : ℝ)) / ((8/10 : ℚ) : ℝ)) ^ 2 ≤ 0.0014 ^ 2 :=
  rest_q (8/10) (183) (-21/1000) 0.0014 0.0215 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.strange_z

theorem row_c : (((massV m0S true 1247 .fermion) - ((1273 : ℚ) : ℝ)) / ((46/10 : ℚ) : ℝ)) ^ 2 ≤ 0.0015 ^ 2 * (1 + 0.0032 ^ 2) ∧
    ((relQ * m0S * ((2 * 1247 : ℚ) : ℝ)) / ((46/10 : ℚ) : ℝ)) ^ 2 ≤ 0.0032 ^ 2 :=
  rest_q (46/10) (2 * 1247) (1/1000) 0.0032 0.0015 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.charm_z

theorem row_g : (((massV m0S false 4644 .boson) - ((2370 : ℚ) : ℝ)) / ((30 : ℚ) : ℝ)) ^ 2 ≤ 0.0165 ^ 2 * (1 + 0.0009 ^ 2) ∧
    ((relQ * m0S * ((4644 : ℚ) : ℝ)) / ((30 : ℚ) : ℝ)) ^ 2 ≤ 0.0009 ^ 2 :=
  rest_q (30) (4644) (16/1000) 0.0009 0.0165 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.glueball_z

theorem row_b : (((massV m0S false 8195 .fermion) - ((4183 : ℚ) : ℝ)) / ((7 : ℚ) : ℝ)) ^ 2 ≤ 0.0215 ^ 2 * (1 + 0.0068 ^ 2) ∧
    ((relQ * m0S * ((8195 : ℚ) : ℝ)) / ((7 : ℚ) : ℝ)) ^ 2 ≤ 0.0068 ^ 2 :=
  rest_q (7) (8195) (21/1000) 0.0068 0.0215 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.bottom_z

theorem row_t : (((massV m0S false 338091 .fermion) - ((172570 : ℚ) : ℝ)) / ((290 : ℚ) : ℝ)) ^ 2 ≤ 0.0025 ^ 2 * (1 + 0.0067 ^ 2) ∧
    ((relQ * m0S * ((338091 : ℚ) : ℝ)) / ((290 : ℚ) : ℝ)) ^ 2 ≤ 0.0067 ^ 2 :=
  rest_q (290) (338091) (2/1000) 0.0067 0.0025 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.top_z

theorem row_W : (((massV m0S false 157455 .boson) - ((803692/10 : ℚ) : ℝ)) / ((133/10 : ℚ) : ℝ)) ^ 2 ≤ 0.0265 ^ 2 * (1 + 0.068 ^ 2) ∧
    ((relQ * m0S * ((157455 : ℚ) : ℝ)) / ((133/10 : ℚ) : ℝ)) ^ 2 ≤ 0.068 ^ 2 :=
  rest_q (133/10) (157455) (-26/1000) 0.068 0.0265 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.W_z

theorem row_Z : (((massV m0S false 178651 .boson) - ((91188 : ℚ) : ℝ)) / ((2 : ℚ) : ℝ)) ^ 2 ≤ 0.0045 ^ 2 * (1 + 0.5124 ^ 2) ∧
    ((relQ * m0S * ((178651 : ℚ) : ℝ)) / ((2 : ℚ) : ℝ)) ^ 2 ≤ 0.5124 ^ 2 :=
  rest_q (2) (178651) (4/1000) 0.5124 0.0045 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.Z_z

theorem row_H : (((massV m0S false 245109 .boson) - ((125110 : ℚ) : ℝ)) / ((110 : ℚ) : ℝ)) ^ 2 ≤ 0.0035 ^ 2 * (1 + 0.0128 ^ 2) ∧
    ((relQ * m0S * ((245109 : ℚ) : ℝ)) / ((110 : ℚ) : ℝ)) ^ 2 ≤ 0.0128 ^ 2 :=
  rest_q (110) (245109) (3/1000) 0.0128 0.0035 (by norm_num) (by norm_num) (by norm_num) (by norm_num) YMEP.BR.Higgs_z

/-! ### the 13 rows and the certified bound -/

noncomputable def rr : Fin 13 → ℝ := ![
  (massV m0S false 1 .fermion - ((51099895 / 10 ^ 8 : ℚ) : ℝ)) / sD0,
  (massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ),
  ((massV m0S false 3481 .fermion) - ((177693 / 100 : ℚ) : ℝ)) / ((9 / 100 : ℚ) : ℝ),
  ((massV m0S false 5 .fermion) - ((216 / 100 : ℚ) : ℝ)) / ((7 / 100 : ℚ) : ℝ),
  ((massV m0S false 9 .fermion) - ((470 / 100 : ℚ) : ℝ)) / ((7 / 100 : ℚ) : ℝ),
  ((massV m0S false 183 .fermion) - ((935 / 10 : ℚ) : ℝ)) / ((8 / 10 : ℚ) : ℝ),
  ((massV m0S true 1247 .fermion) - ((1273 : ℚ) : ℝ)) / ((46 / 10 : ℚ) : ℝ),
  ((massV m0S false 4644 .boson) - ((2370 : ℚ) : ℝ)) / ((30 : ℚ) : ℝ),
  ((massV m0S false 8195 .fermion) - ((4183 : ℚ) : ℝ)) / ((7 : ℚ) : ℝ),
  ((massV m0S false 338091 .fermion) - ((172570 : ℚ) : ℝ)) / ((290 : ℚ) : ℝ),
  ((massV m0S false 157455 .boson) - ((803692 / 10 : ℚ) : ℝ)) / ((133 / 10 : ℚ) : ℝ),
  ((massV m0S false 178651 .boson) - ((91188 : ℚ) : ℝ)) / ((2 : ℚ) : ℝ),
  ((massV m0S false 245109 .boson) - ((125110 : ℚ) : ℝ)) / ((110 : ℚ) : ℝ)]

noncomputable def ρρ : Fin 13 → ℝ := ![
  (relQ * m0S * 1) / sD0,
  (relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ),
  (relQ * m0S * ((3481 : ℚ) : ℝ)) / ((9 / 100 : ℚ) : ℝ),
  (relQ * m0S * ((5 : ℚ) : ℝ)) / ((7 / 100 : ℚ) : ℝ),
  (relQ * m0S * ((9 : ℚ) : ℝ)) / ((7 / 100 : ℚ) : ℝ),
  (relQ * m0S * ((183 : ℚ) : ℝ)) / ((8 / 10 : ℚ) : ℝ),
  (relQ * m0S * ((2 * 1247 : ℚ) : ℝ)) / ((46 / 10 : ℚ) : ℝ),
  (relQ * m0S * ((4644 : ℚ) : ℝ)) / ((30 : ℚ) : ℝ),
  (relQ * m0S * ((8195 : ℚ) : ℝ)) / ((7 : ℚ) : ℝ),
  (relQ * m0S * ((338091 : ℚ) : ℝ)) / ((290 : ℚ) : ℝ),
  (relQ * m0S * ((157455 : ℚ) : ℝ)) / ((133 / 10 : ℚ) : ℝ),
  (relQ * m0S * ((178651 : ℚ) : ℝ)) / ((2 : ℚ) : ℝ),
  (relQ * m0S * ((245109 : ℚ) : ℝ)) / ((110 : ℚ) : ℝ)]

theorem cov_chi2_certified : 0.11 ≤ YMEP.CovChi2.chi2 rr ρρ ∧ YMEP.CovChi2.chi2 rr ρρ ≤ 0.16 := by
  obtain ⟨e1, e2⟩ := r_e_bounds
  obtain ⟨ρe1, ρe2⟩ := rho_e_bounds
  obtain ⟨m1, m2, m3⟩ := muon_row
  apply YMEP.CovChi2.chi2_box rr ρρ
  · exact ⟨e1, e2⟩
  · have h1 := ρe1; have h2 := ρe2; rw [mul_one] at h1 h2
    exact ⟨by simp [ρρ]; linarith, by simp [ρρ]; linarith⟩
  · show 494 ≤ (relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)
    exact m1
  · show -0.0566 ≤ ((massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) /
        ((relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) ∧
      ((massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) /
        ((relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) ≤ -0.0555
    obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
    obtain ⟨q1, q2⟩ := relQ_bounds
    have hv : 0 < relQ * m0S * ((207 : ℚ) : ℝ) := by
      have : (0 : ℝ) < relQ := by linarith
      have : 0 < m0S := by linarith
      positivity
    have hu : ((24 / 10 ^ 7 : ℚ) : ℝ) ≠ 0 := by norm_num
    rw [div_div_div_cancel_right₀ hu]
    exact ⟨m2, m3⟩
  · have hsum : ∑ i : Fin 11, rr i.succ.succ ^ 2 =
        rr 2 ^ 2 + rr 3 ^ 2 + rr 4 ^ 2 + rr 5 ^ 2 + rr 6 ^ 2 + rr 7 ^ 2 + rr 8 ^ 2 + rr 9 ^ 2 + rr 10 ^ 2 +
          rr 11 ^ 2 + rr 12 ^ 2 := by
      simp [Fin.sum_univ_succ]; ring_nf
    rw [hsum]
    have h2 : rr 2 ^ 2 ≤ 0.0115 ^ 2 * (1 + 0.2219 ^ 2) := row_tau.1
    have h3 : rr 3 ^ 2 ≤ 0.0305 ^ 2 * (1 + 0.0005 ^ 2) := row_u.1
    have h4 : rr 4 ^ 2 ≤ 0.0455 ^ 2 * (1 + 0.0008 ^ 2) := row_d.1
    have h5 : rr 5 ^ 2 ≤ 0.0215 ^ 2 * (1 + 0.0014 ^ 2) := row_s.1
    have h6 : rr 6 ^ 2 ≤ 0.0015 ^ 2 * (1 + 0.0032 ^ 2) := row_c.1
    have h7 : rr 7 ^ 2 ≤ 0.0165 ^ 2 * (1 + 0.0009 ^ 2) := row_g.1
    have h8 : rr 8 ^ 2 ≤ 0.0215 ^ 2 * (1 + 0.0068 ^ 2) := row_b.1
    have h9 : rr 9 ^ 2 ≤ 0.0025 ^ 2 * (1 + 0.0067 ^ 2) := row_t.1
    have h10 : rr 10 ^ 2 ≤ 0.0265 ^ 2 * (1 + 0.068 ^ 2) := row_W.1
    have h11 : rr 11 ^ 2 ≤ 0.0045 ^ 2 * (1 + 0.5124 ^ 2) := row_Z.1
    have h12 : rr 12 ^ 2 ≤ 0.0035 ^ 2 * (1 + 0.0128 ^ 2) := row_H.1
    norm_num at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
    linarith
  · have hsum : ∑ i : Fin 11, ρρ i.succ.succ ^ 2 =
        ρρ 2 ^ 2 + ρρ 3 ^ 2 + ρρ 4 ^ 2 + ρρ 5 ^ 2 + ρρ 6 ^ 2 + ρρ 7 ^ 2 + ρρ 8 ^ 2 + ρρ 9 ^ 2 + ρρ 10 ^ 2 +
          ρρ 11 ^ 2 + ρρ 12 ^ 2 := by
      simp [Fin.sum_univ_succ]; ring_nf
    rw [hsum]
    have h2 : ρρ 2 ^ 2 ≤ 0.2219 ^ 2 := row_tau.2
    have h3 : ρρ 3 ^ 2 ≤ 0.0005 ^ 2 := row_u.2
    have h4 : ρρ 4 ^ 2 ≤ 0.0008 ^ 2 := row_d.2
    have h5 : ρρ 5 ^ 2 ≤ 0.0014 ^ 2 := row_s.2
    have h6 : ρρ 6 ^ 2 ≤ 0.0032 ^ 2 := row_c.2
    have h7 : ρρ 7 ^ 2 ≤ 0.0009 ^ 2 := row_g.2
    have h8 : ρρ 8 ^ 2 ≤ 0.0068 ^ 2 := row_b.2
    have h9 : ρρ 9 ^ 2 ≤ 0.0067 ^ 2 := row_t.2
    have h10 : ρρ 10 ^ 2 ≤ 0.068 ^ 2 := row_W.2
    have h11 : ρρ 11 ^ 2 ≤ 0.5124 ^ 2 := row_Z.2
    have h12 : ρρ 12 ^ 2 ≤ 0.0128 ^ 2 := row_H.2
    norm_num at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
    linarith

end YMEP.CovPhys
