import YMEP.LeptonCirculant
import YMEP.ParticleN
import YMEP.LeptonClosure
import YMEP.BallRows

/-!
# YMEP.KoideQ — `Q = 2/3` from maximum entropy; the phase `φ` enters only through the `Z₃`-invariant `3φ` (D14 input, lepton circulant)
-/

namespace YMEP.KoideQ

open Real

/-! ### maximum entropy of the singlet/doublet split -/

/-- binary entropy (nats). -/
noncomputable def ent (p : ℝ) : ℝ := -p * Real.log p - (1 - p) * Real.log (1 - p)

theorem ent_le {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ent p ≤ Real.log 2 := by
  have hq : 0 < 1 - p := by linarith
  have a : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have b : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have la : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h0.ne']; ring
  have lb : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq.ne']; ring
  rw [la] at a; rw [lb] at b
  have ea : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have eb : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
  have a' := mul_le_mul_of_nonneg_left a h0.le
  have b' := mul_le_mul_of_nonneg_left b hq.le
  rw [ea] at a'; rw [eb] at b'
  unfold ent
  nlinarith

theorem ent_eq_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ent p = Real.log 2 ↔ p = 1 / 2 := by
  constructor
  · intro h
    by_contra hne
    have hq : 0 < 1 - p := by linarith
    have hx : 1 / (2 * p) ≠ 1 := by
      intro e; apply hne; field_simp at e; linarith
    have a : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 := Real.log_lt_sub_one_of_pos (by positivity) hx
    have b : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have la : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h0.ne']; ring
    have lb : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq.ne']; ring
    rw [la] at a; rw [lb] at b
    have ea : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
    have eb : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
    have a' := mul_lt_mul_of_pos_left a h0
    have b' := mul_le_mul_of_nonneg_left b hq.le
    rw [ea] at a'; rw [eb] at b'
    unfold ent at h
    nlinarith
  · rintro rfl
    unfold ent
    have : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [this, h2]; ring

/-- singlet fraction of `Σλ²`. -/
noncomputable def pSing (a b : ℝ) : ℝ := 3 * a ^ 2 / (3 * a ^ 2 + 6 * b ^ 2)

theorem pSing_pos {a b : ℝ} (ha : a ≠ 0) : 0 < pSing a b := by
  unfold pSing
  have : 0 < a ^ 2 := by positivity
  positivity

theorem pSing_lt_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : pSing a b < 1 := by
  unfold pSing
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : 0 < b ^ 2 := by positivity
  rw [div_lt_one (by positivity)]; nlinarith

theorem Q_eq_inv {a : ℝ} (ha : a ≠ 0) (b φ : ℝ) :
    (YMEP.Circ.lam0 a b φ ^ 2 + YMEP.Circ.lam1 a b φ ^ 2 + YMEP.Circ.lam2 a b φ ^ 2) /
      (YMEP.Circ.lam0 a b φ + YMEP.Circ.lam1 a b φ + YMEP.Circ.lam2 a b φ) ^ 2 = 1 / (3 * pSing a b) := by
  rw [YMEP.Circ.sum_lam, YMEP.Circ.sum_sq_lam]
  unfold pSing
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : 0 ≤ b ^ 2 := sq_nonneg _
  field_simp

/-- among circulants with `a b ≠ 0`, the singlet/doublet split has maximal entropy exactly when `Q = 2/3`. -/
theorem maxent_iff_Q {a : ℝ} (ha : a ≠ 0) {b : ℝ} (hb : b ≠ 0) (φ : ℝ) :
    ent (pSing a b) = Real.log 2 ↔
      (YMEP.Circ.lam0 a b φ ^ 2 + YMEP.Circ.lam1 a b φ ^ 2 + YMEP.Circ.lam2 a b φ ^ 2) /
        (YMEP.Circ.lam0 a b φ + YMEP.Circ.lam1 a b φ + YMEP.Circ.lam2 a b φ) ^ 2 = 2 / 3 := by
  rw [ent_eq_iff (pSing_pos ha) (pSing_lt_one ha hb), Q_eq_inv ha]
  have hp := pSing_pos (b := b) ha
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    field_simp at h
    linarith

theorem ent_le_all {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : ent (pSing a b) ≤ Real.log 2 :=
  ent_le (pSing_pos ha) (pSing_lt_one ha hb)

/-! ### the cubic: `φ` only through `cos 3φ` -/

theorem e2_circ (a b φ : ℝ) :
    YMEP.Circ.lam0 a b φ * YMEP.Circ.lam1 a b φ + YMEP.Circ.lam0 a b φ * YMEP.Circ.lam2 a b φ +
      YMEP.Circ.lam1 a b φ * YMEP.Circ.lam2 a b φ = 3 * a ^ 2 - 3 * b ^ 2 := by
  unfold YMEP.Circ.lam0 YMEP.Circ.lam1 YMEP.Circ.lam2
  rw [YMEP.Circ.cos_add_2pi3, YMEP.Circ.cos_add_4pi3]
  have ht : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs := Real.sin_sq_add_cos_sq φ
  linear_combination (-(b ^ 2) * sin φ ^ 2) * ht + (-3 * b ^ 2) * hs

theorem e3_circ (a b φ : ℝ) :
    YMEP.Circ.lam0 a b φ * YMEP.Circ.lam1 a b φ * YMEP.Circ.lam2 a b φ = a ^ 3 - 3 * a * b ^ 2 + 2 * b ^ 3 * cos (3 * φ) := by
  unfold YMEP.Circ.lam0 YMEP.Circ.lam1 YMEP.Circ.lam2
  rw [YMEP.Circ.cos_add_2pi3, YMEP.Circ.cos_add_4pi3, Real.cos_three_mul]
  have ht : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs := Real.sin_sq_add_cos_sq φ
  linear_combination (-(a + 2 * b * cos φ) * b ^ 2 * sin φ ^ 2) * ht + (-(a + 2 * b * cos φ) * 3 * b ^ 2) * hs

/-! ### the model's own lepton masses realise `Q = 2/3` and `3φ = 2/3` -/

/-- `√(m_e/m₀)`, `√(m_μ/m₀)`, `√(m_τ/m₀)` for the integers `(1, 207, 3481)` with the model's offsets. -/
noncomputable def uE : ℝ := Real.sqrt (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar)
noncomputable def uM : ℝ := Real.sqrt 207
noncomputable def uT : ℝ := Real.sqrt (3481 + YMEP.StrandEq.deltaSlipV false 3481 .fermion)

theorem uE_bounds : 1.000549 ≤ uE ∧ uE ≤ 1.000591 := by
  obtain ⟨d1, d2⟩ := YMEP.Lepton.delta_bounds (R := YMEP.Lepton.Rstar) YMEP.Lepton.Rstar_mem.1 YMEP.Lepton.Rstar_mem.2
  unfold uE
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith
  · rw [Real.sqrt_le_iff]; constructor <;> nlinarith

theorem uM_bounds : 14.38749456 ≤ uM ∧ uM ≤ 14.38749457 := by
  have := YMEP.ParticleN.sqrt207_bounds
  unfold uM
  exact ⟨this.1.le, this.2.le⟩

theorem uT_bounds : 59.002257 ≤ uT ∧ uT ≤ 59.00226 := by
  have ht := YMEP.BR.tau_delta
  rw [abs_le] at ht
  push_cast at ht
  unfold uT
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith [ht.1, ht.2]
  · rw [Real.sqrt_le_iff]; constructor <;> nlinarith [ht.1, ht.2]

theorem model_Q : |(uE ^ 2 + uM ^ 2 + uT ^ 2) / (uE + uM + uT) ^ 2 - 2 / 3| ≤ 4e-6 := by
  obtain ⟨e1, e2⟩ := uE_bounds
  obtain ⟨m1, m2⟩ := uM_bounds
  obtain ⟨t1, t2⟩ := uT_bounds
  have hS : 0 < uE + uM + uT := by linarith
  have hS2 : (74.39030056) ^ 2 ≤ (uE + uM + uT) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hS2' : (uE + uM + uT) ^ 2 ≤ (74.390346) ^ 2 := pow_le_pow_left₀ hS.le (by linarith) 2
  have hT1 : 1.000549 ^ 2 + 14.38749456 ^ 2 + 59.002257 ^ 2 ≤ uE ^ 2 + uM ^ 2 + uT ^ 2 := by
    have a := pow_le_pow_left₀ (by norm_num) e1 2
    have b := pow_le_pow_left₀ (by norm_num) m1 2
    have c := pow_le_pow_left₀ (by norm_num) t1 2
    linarith
  have hT2 : uE ^ 2 + uM ^ 2 + uT ^ 2 ≤ 1.000591 ^ 2 + 14.38749457 ^ 2 + 59.00226 ^ 2 := by
    have a := pow_le_pow_left₀ (by linarith) e2 2
    have b := pow_le_pow_left₀ (by linarith) m2 2
    have c := pow_le_pow_left₀ (by linarith) t2 2
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    norm_num at hS2' hT1 hT2 ⊢
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    norm_num at hS2 hT1 hT2 ⊢
    nlinarith

theorem cos_two_thirds : 0.7858872 ≤ cos (2 / 3) ∧ cos (2 / 3) ≤ 0.7858873 := by
  have h := YMEP.Trig.cos_taylor (x := 2 / 3) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hp : |YMEP.Trig.cosPoly (2 / 3) - 0.78588726077| < 1e-9 := by
    rw [abs_lt]; constructor <;> norm_num [YMEP.Trig.cosPoly]
  have ht : (|(2 : ℝ) / 3| ^ 15 * YMEP.Trig.tayK) < 1e-12 := by
    rw [abs_of_pos (by norm_num)]; unfold YMEP.Trig.tayK; norm_num
  rw [abs_le] at h; rw [abs_lt] at hp
  constructor <;> linarith [h.1, h.2, hp.1, hp.2]

/-- `27 e₃/e₁³ = −½ + cos(3φ)/√2` when `b² = a²/2`; for the model's lepton triple it equals the value at `3φ = 2/3` to `10⁻⁵`. -/
theorem model_cos3phi :
    |27 * (uE * uM * uT) / (uE + uM + uT) ^ 3 - (cos (2 / 3) / Real.sqrt 2 - 1 / 2)| ≤ 1e-5 := by
  obtain ⟨e1, e2⟩ := uE_bounds
  obtain ⟨m1, m2⟩ := uM_bounds
  obtain ⟨t1, t2⟩ := uT_bounds
  obtain ⟨c1, c2⟩ := cos_two_thirds
  obtain ⟨s1, s2⟩ := YMEP.Circ.sqrt2_b
  have hS : 0 < uE + uM + uT := by linarith
  have hS3 : (74.39030056) ^ 3 ≤ (uE + uM + uT) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hS3' : (uE + uM + uT) ^ 3 ≤ (74.390346) ^ 3 := pow_le_pow_left₀ hS.le (by linarith) 3
  have hP1 : 1.000549 * 14.38749456 * 59.002257 ≤ uE * uM * uT :=
    mul_le_mul (mul_le_mul e1 m1 (by norm_num) (by linarith)) t1 (by norm_num) (by positivity)
  have hP2 : uE * uM * uT ≤ 1.000591 * 14.38749457 * 59.00226 :=
    mul_le_mul (mul_le_mul e2 m2 (by linarith) (by norm_num)) t2 (by linarith) (by positivity)
  have hq1 : 27 * (1.000549 * 14.38749456 * 59.002257) / (74.390346) ^ 3 ≤ 27 * (uE * uM * uT) / (uE + uM + uT) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hP1, hS3', mul_nonneg (by positivity : (0 : ℝ) ≤ 27 * (1.000549 * 14.38749456 * 59.002257)) (sub_nonneg.2 hS3')]
  have hq2 : 27 * (uE * uM * uT) / (uE + uM + uT) ^ 3 ≤ 27 * (1.000591 * 14.38749457 * 59.00226) / (74.39030056) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hP2, hS3]
  have hc : 0.7858872 / 1.41421357 - 1 / 2 ≤ cos (2 / 3) / Real.sqrt 2 - 1 / 2 := by
    have : 0.7858872 / 1.41421357 ≤ cos (2 / 3) / Real.sqrt 2 :=
      div_le_div₀ (by linarith) c1 (by norm_num) s2.le
    linarith
  have hc' : cos (2 / 3) / Real.sqrt 2 - 1 / 2 ≤ 0.7858873 / 1.41421356 - 1 / 2 := by
    have : cos (2 / 3) / Real.sqrt 2 ≤ 0.7858873 / 1.41421356 :=
      div_le_div₀ (by norm_num) c2 (by norm_num) s1.le
    linarith
  rw [abs_le]
  norm_num at hq1 hq2 hc hc' ⊢
  constructor <;> linarith

end YMEP.KoideQ
