import YMEP.TrigEnclosure
import YMEP.CrystalParamsNumerics
import YMEP.StrandEquation
import YMEP.M0Numerics
import YMEP.V2Constants

/-!
# YMEP.SlipNumerics — certified `δ_slip` for the rows of Table 3
-/

namespace YMEP.Slip

open Real YMEP.Lepton YMEP.Crystal

theorem pi_tight : 3.14159265358979323846 < π ∧ π < 3.14159265358979323847 := ⟨pi_gt_d20, pi_lt_d20⟩

theorem sqrt5_tight : 2.2360679774997896964 < √5 ∧ √5 < 2.2360679774997896965 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cos_pi_ten_sq : cos (π / 10) ^ 2 = (5 + √5) / 8 := by
  have h := Real.cos_sq (π / 10)
  have e : 2 * (π / 10) = π / 5 := by ring
  rw [h, e, Real.cos_pi_div_five]; ring

theorem xiB_tight : 0.0071460336667264888 < xiB ∧ xiB < 0.0071460336667264889 := by
  obtain ⟨p1, p2⟩ := pi_tight
  obtain ⟨s1, s2⟩ := sqrt5_tight
  have hα : YMEP.AlphaParams.alpha = 1 / 137.035999084 := rfl
  unfold xiB
  rw [cos_pi_ten_sq, hα]
  constructor <;> nlinarith [mul_pos (show (0:ℝ) < 1 / 137.035999084 by norm_num) (show (0:ℝ) < π by linarith)]

theorem sqrtAlpha_tight : 0.085424543131841220 < √(YMEP.AlphaParams.alpha) ∧ √(YMEP.AlphaParams.alpha) < 0.085424543131841221 := by
  have hα : YMEP.AlphaParams.alpha = 1 / 137.035999084 := rfl
  rw [hα]
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem phiZak_tight : 0.89073219416483120 < phiZak ∧ phiZak < 0.89073219416483122 := by
  obtain ⟨a, b⟩ := sqrtAlpha_tight
  unfold phiZak
  have h0 : 0 < √(YMEP.AlphaParams.alpha) := by linarith
  have e : √(YMEP.AlphaParams.alpha) * 10 * (1 + √(YMEP.AlphaParams.alpha) / 2)
      = 10 * √(YMEP.AlphaParams.alpha) + 5 * √(YMEP.AlphaParams.alpha) ^ 2 := by ring
  rw [e]
  have sq1 : (0.085424543131841220 : ℝ) ^ 2 < √(YMEP.AlphaParams.alpha) ^ 2 := by gcongr
  have sq2 : √(YMEP.AlphaParams.alpha) ^ 2 < (0.085424543131841221 : ℝ) ^ 2 := by gcongr
  constructor <;> norm_num at sq1 sq2 ⊢ <;> linarith

theorem kF_tight : 0.01071905050008973 < 1.5 * xiB ∧ 1.5 * xiB < 0.01071905050008974 := by
  obtain ⟨a, b⟩ := xiB_tight
  constructor <;> linarith


/-! ## Helper lemmas -/

open YMEP.Trig

theorem atan_lower_of_le {y y0 : ℝ} (h : y0 ≤ y) (h0 : 0 ≤ y0) (h1 : y0 < 1) (k : ℕ) {L : ℝ}
    (hL : L ≤ atanS y0 (2 * k)) : L ≤ arctan y :=
  le_trans hL (le_trans (arctan_enc h0 h1 k).1 (Real.arctan_strictMono.monotone h))

theorem atan_upper_of_le {y y1 : ℝ} (h : y ≤ y1) (h0 : 0 ≤ y1) (h1 : y1 < 1) (k : ℕ) {U : ℝ}
    (hU : atanS y1 (2 * k + 1) ≤ U) : arctan y ≤ U :=
  le_trans (Real.arctan_strictMono.monotone h) (le_trans (arctan_enc h0 h1 k).2 hU)

theorem arctan_big (y : ℝ) (hy : 0 < y) : arctan y = π / 2 - arctan y⁻¹ := by
  have := Real.arctan_inv_of_pos (x := y⁻¹) (by positivity)
  rw [inv_inv] at this
  exact this

theorem atan_lower_big {y y0 z pl L : ℝ} (h : y0 ≤ y) (hy0 : 0 < y0) (hz : y0⁻¹ ≤ z) (hz1 : z < 1) (k : ℕ)
    (hp : pl ≤ π) (hL : L ≤ pl / 2 - atanS z (2 * k + 1)) : L ≤ arctan y := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have a := arctan_big y0 hy0
  have b : arctan y0⁻¹ ≤ arctan z := Real.arctan_strictMono.monotone hz
  have c := (arctan_enc hz0 hz1 k).2
  have d : arctan y0 ≤ arctan y := Real.arctan_strictMono.monotone h
  linarith

theorem atan_upper_big {y y1 z ph U : ℝ} (h : y ≤ y1) (hy : 0 < y) (hz0 : 0 ≤ z) (hz : z ≤ y1⁻¹) (hz1 : z < 1)
    (k : ℕ) (hp : π ≤ ph) (hU : ph / 2 - atanS z (2 * k) ≤ U) : arctan y ≤ U := by
  have hy1 : 0 < y1 := lt_of_lt_of_le hy h
  have a := arctan_big y1 hy1
  have b : arctan z ≤ arctan y1⁻¹ := Real.arctan_strictMono.monotone hz
  have c := (arctan_enc hz0 hz1 k).1
  have d : arctan y ≤ arctan y1 := Real.arctan_strictMono.monotone h
  linarith

theorem mul_enc {k kl kh d dl dh M : ℝ} (hk1 : kl ≤ k) (hk2 : k ≤ kh) (hkl : 0 ≤ kl)
    (h1 : dl ≤ d) (h2 : d ≤ dh) (hM1 : -M ≤ dl) (hM2 : dh ≤ M) :
    kl * dl - (kh - kl) * M ≤ k * d ∧ k * d ≤ kl * dh + (kh - kl) * M := by
  have hd : |d| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hM : 0 ≤ M := le_trans (abs_nonneg d) hd
  have hkk : |k - kl| ≤ kh - kl := by rw [abs_of_nonneg (by linarith)]; linarith
  have hp : |(k - kl) * d| ≤ (kh - kl) * M := by
    rw [abs_mul]; exact mul_le_mul hkk hd (abs_nonneg _) (by linarith)
  have hq := abs_le.mp hp
  have e : k * d = kl * d + (k - kl) * d := by ring
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hkl]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hkl]

/-! ## Generated enclosures (generator in the session scratchpad; every statement is checked by Lean) -/

theorem Cv_tight : 21.98137316521291 < YMEP.PhaseSlip.Cv 10 xiB ∧ YMEP.PhaseSlip.Cv 10 xiB < 21.981373165212911 := by
  obtain ⟨p1, p2⟩ := pi_tight
  obtain ⟨x1, x2⟩ := xiB_tight
  unfold YMEP.PhaseSlip.Cv
  have hx0 : 0 < xiB := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem nuPi_tight : 0.02274653163121244969 < YMEP.PhaseSlip.nu 10 xiB / π ∧ YMEP.PhaseSlip.nu 10 xiB / π < 0.02274653163121245002 := by
  obtain ⟨p1, p2⟩ := pi_tight
  obtain ⟨x1, x2⟩ := xiB_tight
  unfold YMEP.PhaseSlip.nu
  have hx0 : 0 < xiB := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem sqrt34_tight : 0.8660254037844386 < √(3 / 4 : ℝ) ∧ √(3 / 4 : ℝ) < 0.8660254037844387 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem AF_tight : 0.5861130991 < AF ∧ AF < 0.5861131276 := by
  obtain ⟨x1, x2⟩ := xiB_tight
  obtain ⟨r1, r2⟩ := Rstar_bounds
  obtain ⟨s1, s2⟩ := sqrt34_tight
  have hx0 : 0 < xiB := by linarith
  have hr0 : 0 < Rstar := by linarith
  unfold AF
  have e : 1 / xiB * (1 / Rstar) * √(3 / 4 : ℝ) = √(3 / 4 : ℝ) / (xiB * Rstar) := by field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_pos hx0 hr0]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hx0 hr0]

theorem sector_boson_tight : -0.1193662074 < YMEP.StrandEq.sectorOf .boson ∧ YMEP.StrandEq.sectorOf .boson < -0.1193662073 := by
  obtain ⟨p1, p2⟩ := pi_tight
  unfold YMEP.StrandEq.sectorOf
  rw [YMEP.AlphaParams.phiBoson_ten]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem fN_9 : 10.63962614367247 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 9 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 9 < 10.63962614367248 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  obtain ⟨p1, p2⟩ := pi_tight
  have hl : 1.18218068263027504633 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 9) :=
    atan_lower_big (y0 := 2.442374796134767777777777777777) (z := 0.4094375693618241090948320666) (pl := 3.14159265358979323846) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) (by norm_num) 19
      (by linarith) (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 9) ≤ 1.1821806826302750623 :=
    atan_upper_big (y1 := 2.442374796134767888888888888889) (z := 0.409437569361824090468262821608) (ph := 3.14159265358979323847)
      (by rw [div_le_iff₀ (by norm_num)]; linarith) (by rw [div_pos_iff_of_pos_right (by norm_num)]; linarith) (by norm_num) (by norm_num) (by norm_num) 19
      (by linarith) (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_183 : 21.87656293082147 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 183 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 183 < 21.87656293082149 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.11954405973126491498 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 183) :=
    atan_lower_of_le (y0 := 0.120116793252529562841530054644) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 9
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 183) ≤ 0.11954405973126492038 :=
    atan_upper_of_le (y1 := 0.120116793252529568306010928962) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 9
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_207 : 21.89930442056631 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207 < 21.89930442056632 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.1057937411621561303 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 207) :=
    atan_lower_of_le (y0 := 0.10619020852759859903381642512) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 8
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 207) ≤ 0.10579374116215613509 :=
    atan_upper_of_le (y1 := 0.106190208527598603864734299517) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 8
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_3481 : 21.98108100251542 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 3481 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 3481 < 21.98108100251543 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00631458805013370372 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 3481) :=
    atan_lower_of_le (y0 := 0.006314671980813820741166331513) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 4
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 3481) ≤ 0.00631458805013370401 :=
    atan_upper_of_le (y1 := 0.006314671980813821028440103419) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 4
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_4644 : 21.98120901065625 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 4644 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 4644 < 21.98120901065626 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00473324914096818591 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 4644) :=
    atan_lower_of_le (y0 := 0.004733284488633270887166236003) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 4
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 4644) ≤ 0.00473324914096818614 :=
    atan_upper_of_le (y1 := 0.004733284488633271102497846684) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 4
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_8195 : 21.98132044909605 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 8195 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 8195 < 21.98132044909606 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00268228437450836591 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 8195) :=
    atan_lower_of_le (y0 := 0.002682290807225492373398413666) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 4
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 8195) ≤ 0.00268228437450836604 :=
    atan_upper_of_le (y1 := 0.002682290807225492495424039049) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 4
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_157455 : 21.98137302241222 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 157455 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 157455 < 21.98137302241223 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00013960416006104745 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 157455) :=
    atan_lower_of_le (y0 := 0.000139604160967977580896129052) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 3
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 157455) ≤ 0.00013960416006104747 :=
    atan_upper_of_le (y1 := 0.00013960416096797758724714998) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 3
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_178651 : 21.98137305428717 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 178651 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 178651 < 21.98137305428719 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00012304086209585829 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 178651) :=
    atan_lower_of_le (y0 := 0.000123040862716765705201762094) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 3
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 178651) ≤ 0.0001230408620958583 :=
    atan_upper_of_le (y1 := 0.000123040862716765710799267847) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 3
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_245109 : 21.9813731062845 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 245109 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 245109 < 21.98137310628451 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00008967999178440818 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 245109) :=
    atan_lower_of_le (y0 := 0.00008967999202482532261157281) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 2
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 245109) ≤ 0.00008967999178440819 :=
    atan_upper_of_le (y1 := 0.000089679992024825326691390362) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 2
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem fN_338091 : 21.98137313424042 < YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 338091 ∧ YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 338091 < 21.98137313424044 := by
  obtain ⟨c1, c2⟩ := Cv_tight
  have hl : 0.00006501614397969904 ≤ arctan (YMEP.PhaseSlip.Cv 10 xiB / 338091) :=
    atan_lower_of_le (y0 := 0.000065016144071308937534569095) (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 2
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have hu : arctan (YMEP.PhaseSlip.Cv 10 xiB / 338091) ≤ 0.00006501614397969905 :=
    atan_upper_of_le (y1 := 0.000065016144071308940492352651) (by rw [div_le_iff₀ (by norm_num)]; linarith) (by norm_num) (by norm_num) 2
      (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  unfold YMEP.PhaseSlip.fN
  constructor <;> nlinarith

theorem sinK_9 : 0.834488382291 < Real.sin (1.5 * xiB * 9 + phiZak) ∧ Real.sin (1.5 * xiB * 9 + phiZak) < 0.834488382294 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 9 + phiZak) (xl := 0.98720364866563877) (xh := 0.98720364866563888)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := -0.583592678129257795) (w := 0.000000000000000056) 0 1 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_183 : 0.285256673606 < Real.sin (1.5 * xiB * 183 + phiZak) ∧ Real.sin (1.5 * xiB * 183 + phiZak) < 0.285256673609 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 183 + phiZak) (xl := 2.85231843568125179) (xh := 2.85231843568125364)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := -0.289274217908540524) (w := 0.000000000000000926) 0 2 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_207 : 0.03201153614 < Real.sin (1.5 * xiB * 207 + phiZak) ∧ Real.sin (1.5 * xiB * 207 + phiZak) < 0.032011536143 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 207 + phiZak) (xl := 3.10957564768340531) (xh := 3.1095756476834074)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := -0.032017005906386884) (w := 0.000000000000001046) 0 2 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_3481 : 0.483488093631 < Real.sin (1.5 * xiB * 3481 + phiZak) ∧ Real.sin (1.5 * xiB * 3481 + phiZak) < 0.483488093634 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 3481 + phiZak) (xl := 38.20374698497718133) (xh := 38.20374698497721616)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := 0.504635141899679883) (w := 0.000000000000017416) 6 0 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_4644 : 0.393577784074 < Real.sin (1.5 * xiB * 4644 + phiZak) ∧ Real.sin (1.5 * xiB * 4644 + phiZak) < 0.393577784077 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 4644 + phiZak) (xl := 50.67000271658153732) (xh := 50.67000271658158378)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := 0.404520259144868734) (w := 0.000000000000023231) 8 0 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_8195 : 0.695242152586 < Real.sin (1.5 * xiB * 8195 + phiZak) ∧ Real.sin (1.5 * xiB * 8195 + phiZak) < 0.695242152589 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 8195 + phiZak) (xl := 88.73335104240016855) (xh := 88.73335104240025052)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := 0.768756741885998857) (w := 0.000000000000040987) 14 0 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_157455 : -0.998607597266 < Real.sin (1.5 * xiB * 157455 + phiZak) ∧ Real.sin (1.5 * xiB * 157455 + phiZak) < -0.998607597261 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 157455 + phiZak) (xl := 1688.65882868579326835) (xh := 1688.65882868579484292)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := 0.05277738128018996) (w := 0.000000000000787288) 268 3 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_178651 : -0.48965637355 < Real.sin (1.5 * xiB * 178651 + phiZak) ∧ Real.sin (1.5 * xiB * 178651 + phiZak) < -0.489656373545 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 178651 + phiZak) (xl := 1915.85982308569518543) (xh := 1915.85982308569697196)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := -0.511695604077796769) (w := 0.000000000000893269) 305 0 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_245109 : 0.959878842857 < Real.sin (1.5 * xiB * 245109 + phiZak) ∧ Real.sin (1.5 * xiB * 245109 + phiZak) < 0.959878842863 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 245109 + phiZak) (xl := 2628.22648122065846177) (xh := 2628.22648122066091288)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := 0.284226492797643349) (w := 0.00000000000122556) 418 1 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem sinK_338091 : -0.472995387116 < Real.sin (1.5 * xiB * 338091 + phiZak) ∧ Real.sin (1.5 * xiB * 338091 + phiZak) < -0.472995387109 := by
  obtain ⟨k1, k2⟩ := kF_tight
  obtain ⟨f1, f2⟩ := phiZak_tight
  have h := sin_enc (x := 1.5 * xiB * 338091 + phiZak) (xl := 3624.90523482000173663) (xh := 3624.90523482000511756)
    (pl := 3.14159265358979323846) (ph := 3.14159265358979323847) (c := -0.492687422617970094) (w := 0.000000000001690472) 577 0 (by norm_num)
    (by linarith) (by linarith) pi_tight.1 pi_tight.2 (by norm_num) (by norm_num) (by norm_num)
  simp only [qpoly, sinPoly, cosPoly, tayK] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem delta_3481 : 0.2664764 < YMEP.StrandEq.deltaFree 3481 .fermion ∧ YMEP.StrandEq.deltaFree 3481 .fermion < 0.2664765 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_3481
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_3481
  obtain ⟨t1, t2⟩ := sinK_207
  have b0 : YMEP.StrandEq.sectorOf .fermion = 0 := by simp [YMEP.StrandEq.sectorOf]
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 3481 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.0817765819491) (dh := 0.08177658194912) (M := 0.081777) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 3481 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := 0.451476557488) (dh := 0.451476557494) (M := 0.451477) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((3481 : ℕ) : ℝ)| = 3481 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_9 : 0.2142235 < YMEP.StrandEq.deltaFree 9 .fermion ∧ YMEP.StrandEq.deltaFree 9 .fermion < 0.2142236 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_9
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_9
  obtain ⟨t1, t2⟩ := sinK_207
  have b0 : YMEP.StrandEq.sectorOf .fermion = 0 := by simp [YMEP.StrandEq.sectorOf]
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 9 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := -11.25967827689385) (dh := -11.25967827689383) (M := 11.259679) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 9 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := 0.802476846148) (dh := 0.802476846154) (M := 0.802477) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((9 : ℕ) : ℝ)| = 9 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_183 : 0.1479129 < YMEP.StrandEq.deltaFree 183 .fermion ∧ YMEP.StrandEq.deltaFree 183 .fermion < 0.1479131 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_183
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_183
  obtain ⟨t1, t2⟩ := sinK_207
  have b0 : YMEP.StrandEq.sectorOf .fermion = 0 := by simp [YMEP.StrandEq.sectorOf]
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 183 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := -0.02274148974485) (dh := -0.02274148974482) (M := 0.022742) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 183 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := 0.253245137463) (dh := 0.253245137469) (M := 0.253246) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((183 : ℕ) : ℝ)| = 183 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_8195 : 0.3905937 < YMEP.StrandEq.deltaFree 8195 .fermion ∧ YMEP.StrandEq.deltaFree 8195 .fermion < 0.3905938 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_8195
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_8195
  obtain ⟨t1, t2⟩ := sinK_207
  have b0 : YMEP.StrandEq.sectorOf .fermion = 0 := by simp [YMEP.StrandEq.sectorOf]
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 8195 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.08201602852973) (dh := 0.08201602852975) (M := 0.082017) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 8195 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := 0.663230616443) (dh := 0.663230616449) (M := 0.663231) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((8195 : ℕ) : ℝ)| = 8195 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_338091 : -0.2941245 < YMEP.StrandEq.deltaFree 338091 .fermion ∧ YMEP.StrandEq.deltaFree 338091 .fermion < -0.2941243 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_338091
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_338091
  obtain ⟨t1, t2⟩ := sinK_207
  have b0 : YMEP.StrandEq.sectorOf .fermion = 0 := by simp [YMEP.StrandEq.sectorOf]
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 338091 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.0820687136741) (dh := 0.08206871367413) (M := 0.082069) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 338091 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := -0.505006923259) (dh := -0.505006923249) (M := 0.505007) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((338091 : ℕ) : ℝ)| = 338091 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_4644 : 0.0944155 < YMEP.StrandEq.deltaFree 4644 .boson ∧ YMEP.StrandEq.deltaFree 4644 .boson < 0.0944156 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_4644
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_4644
  obtain ⟨t1, t2⟩ := sinK_207
  obtain ⟨b1, b2⟩ := sector_boson_tight
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 4644 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.08190459008993) (dh := 0.08190459008995) (M := 0.081905) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 4644 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := 0.361566247931) (dh := 0.361566247937) (M := 0.361567) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((4644 : ℕ) : ℝ)| = 4644 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_157455 : -0.7215589 < YMEP.StrandEq.deltaFree 157455 .boson ∧ YMEP.StrandEq.deltaFree 157455 .boson < -0.7215587 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_157455
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_157455
  obtain ⟨t1, t2⟩ := sinK_207
  obtain ⟨b1, b2⟩ := sector_boson_tight
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 157455 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.0820686018459) (dh := 0.08206860184592) (M := 0.082069) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 157455 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := -1.030619133409) (dh := -1.030619133401) (M := 1.03062) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((157455 : ℕ) : ℝ)| = 157455 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_178651 : -0.4232559 < YMEP.StrandEq.deltaFree 178651 .boson ∧ YMEP.StrandEq.deltaFree 178651 .boson < -0.4232558 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_178651
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_178651
  obtain ⟨t1, t2⟩ := sinK_207
  obtain ⟨b1, b2⟩ := sector_boson_tight
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 178651 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.08206863372085) (dh := 0.08206863372088) (M := 0.082069) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 178651 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := -0.521667909693) (dh := -0.521667909685) (M := 0.521668) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((178651 : ℕ) : ℝ)| = 178651 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

theorem delta_245109 : 0.4263357 < YMEP.StrandEq.deltaFree 245109 .boson ∧ YMEP.StrandEq.deltaFree 245109 .boson < 0.4263358 := by
  obtain ⟨n1, n2⟩ := nuPi_tight
  obtain ⟨a1, a2⟩ := AF_tight
  obtain ⟨f1, f2⟩ := fN_245109
  obtain ⟨g1, g2⟩ := fN_207
  obtain ⟨s1, s2⟩ := sinK_245109
  obtain ⟨t1, t2⟩ := sinK_207
  obtain ⟨b1, b2⟩ := sector_boson_tight
  have hv := mul_enc (k := YMEP.PhaseSlip.nu 10 xiB / π) (kl := 0.02274653163121244969) (kh := 0.02274653163121245002)
    (d := YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 245109 - YMEP.PhaseSlip.fN (YMEP.PhaseSlip.Cv 10 xiB) 207)
    (dl := 0.08206868571818) (dh := 0.0820686857182) (M := 0.082069) n1.le n2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf := mul_enc (k := AF) (kl := 0.5861130991) (kh := 0.5861131276)
    (d := Real.sin (1.5 * xiB * 245109 + phiZak) - Real.sin (1.5 * xiB * 207 + phiZak))
    (dl := 0.927867306714) (dh := 0.927867306723) (M := 0.927868) a1.le a2.le (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have habs : |((245109 : ℕ) : ℝ)| = 245109 := by norm_num
  unfold YMEP.StrandEq.deltaFree YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
  rw [habs]
  constructor <;> norm_num at hv hf ⊢ <;> linarith [hv.1, hv.2, hf.1, hf.2]

/-! ## Tight `m₀` (13 digits) -/

theorem mStarScript_tight : 2.435323461562e21 < YMEP.V2Constants.mPlStarScriptMeV ∧ YMEP.V2Constants.mPlStarScriptMeV < 2.435323461563e21 := by
  obtain ⟨p1, p2⟩ := pi_tight
  have hp : (0:ℝ) < π := pi_pos
  have hh : 0 < YMEP.V2Constants.hbarScript := by unfold YMEP.V2Constants.hbarScript; norm_num
  have he : 0 < YMEP.V2Constants.eVkgScript := by unfold YMEP.V2Constants.eVkgScript; norm_num
  have key : YMEP.V2Constants.mPlStarScriptMeV ^ 2 =
      1.054571817e-34 * 299792458 / 6.67430e-11 / (1.78266192e-36 * 1e6) ^ 2 / (8 * π) := by
    unfold YMEP.V2Constants.mPlStarScriptMeV
    rw [YMEP.V2Constants.mPlStarWith_sq hh he]
    rfl
  have hS : 0 ≤ YMEP.V2Constants.mPlStarScriptMeV := by
    unfold YMEP.V2Constants.mPlStarScriptMeV YMEP.V2Constants.mPlStarWith YMEP.V2Constants.hbarScript YMEP.V2Constants.eVkgScript YMEP.V2Constants.cLight YMEP.V2Constants.Gnewton; positivity
  constructor
  · apply YMEP.V2Constants.lt_of_sq_lt' (by norm_num) hS
    rw [key, lt_div_iff₀ (by positivity)]
    nlinarith
  · apply YMEP.V2Constants.lt_of_sq_lt'' (by norm_num) hS
    rw [key, div_lt_iff₀ (by positivity)]
    nlinarith

theorem mStarCodata_tight : 2.435323460084e21 < YMEP.V2Constants.mPlStarMeV ∧ YMEP.V2Constants.mPlStarMeV < 2.435323460085e21 := by
  obtain ⟨p1, p2⟩ := pi_tight
  have hp : (0:ℝ) < π := pi_pos
  have hS := YMEP.V2Constants.mPlStar_nonneg
  have hsq := YMEP.V2Constants.mPlStar_sq
  constructor
  · apply YMEP.V2Constants.lt_of_sq_lt' (by norm_num) hS
    rw [hsq, lt_div_iff₀ (by unfold YMEP.V2Constants.Gnewton YMEP.V2Constants.eCharge; positivity)]
    unfold YMEP.V2Constants.hPlanck YMEP.V2Constants.cLight YMEP.V2Constants.Gnewton YMEP.V2Constants.eCharge
    nlinarith [mul_pos hp hp]
  · apply YMEP.V2Constants.lt_of_sq_lt'' (by norm_num) hS
    rw [hsq, div_lt_iff₀ (by unfold YMEP.V2Constants.Gnewton YMEP.V2Constants.eCharge; positivity)]
    unfold YMEP.V2Constants.hPlanck YMEP.V2Constants.cLight YMEP.V2Constants.Gnewton YMEP.V2Constants.eCharge
    nlinarith [mul_pos hp hp]

theorem cos2_tight : 0.90450849718747371 < cos (π / 10) ^ 2 ∧ cos (π / 10) ^ 2 < 0.90450849718747372 := by
  obtain ⟨s1, s2⟩ := sqrt5_tight
  rw [cos_pi_ten_sq]
  constructor <;> linarith

theorem m0Script_tight :
    0.5104266089819 < YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarScriptMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) ∧
    YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarScriptMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) < 0.5104266089822 := by
  obtain ⟨m1, m2⟩ := mStarScript_tight
  obtain ⟨c1, c2⟩ := cos2_tight
  unfold YMEP.M0.m0Formula YMEP.AlphaParams.alpha
  have hb : (0:ℝ) ≤ 1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)) := by norm_num
  have hM : (0:ℝ) < YMEP.V2Constants.mPlStarScriptMeV := by linarith
  constructor
  · have h1 : (0.5104266089819 : ℝ) < ((1:ℝ) * 1000 / 15) * 2.435323461562e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.90450849718747371 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) := by
      norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : ((1:ℝ) * 1000 / 15) * 2.435323461563e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.90450849718747372 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) < 0.5104266089822 := by
      norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

theorem m0Codata_tight :
    0.5104266086721 < YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) ∧
    YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) < 0.5104266086724 := by
  obtain ⟨m1, m2⟩ := mStarCodata_tight
  obtain ⟨c1, c2⟩ := cos2_tight
  unfold YMEP.M0.m0Formula YMEP.AlphaParams.alpha
  have hb : (0:ℝ) ≤ 1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)) := by norm_num
  have hM : (0:ℝ) < YMEP.V2Constants.mPlStarMeV := by linarith
  constructor
  · have h1 : (0.5104266086721 : ℝ) < ((1:ℝ) * 1000 / 15) * 2.435323460084e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.90450849718747371 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) := by
      norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : ((1:ℝ) * 1000 / 15) * 2.435323460085e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.90450849718747372 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) < 0.5104266086724 := by
      norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

/-! ## Up quark: `δ_PN(5)` -/

theorem arctan_two_tight : 1.10714871779409050299 ≤ arctan 2 ∧ arctan 2 ≤ 1.10714871779409050312 := by
  obtain ⟨p1, p2⟩ := pi_tight
  constructor
  · exact atan_lower_big (y0 := 2) (z := 0.5) (pl := 3.14159265358979323846) le_rfl (by norm_num) (by norm_num) (by norm_num) 14
      (by linarith) (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  · exact atan_upper_big (y1 := 2) (z := 0.5) (ph := 3.14159265358979323847) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) 14
      (by linarith) (by simp only [atanS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

theorem deltaPN_5_tight : -0.7724254057 < YMEP.StrandEq.deltaPNv 5 ∧ YMEP.StrandEq.deltaPNv 5 < -0.7724254056 := by
  obtain ⟨p1, p2⟩ := pi_tight
  obtain ⟨t1, t2⟩ := arctan_two_tight
  have hp : (0:ℝ) < π := pi_pos
  have hu1 : 0.35241638234956672581 ≤ arctan 2 / π := by
    rw [le_div_iff₀ hp]; nlinarith
  have hu2 : arctan 2 / π ≤ 0.35241638234956672586 := by
    rw [div_le_iff₀ hp]; nlinarith
  have e : YMEP.StrandEq.deltaPNv 5 =
      -2 * (arctan 2 / π) * (1 + 10 * YMEP.AlphaParams.alpha) - 2 * YMEP.AlphaParams.alpha * arctan 2 := by
    unfold YMEP.StrandEq.deltaPNv YMEP.AlphaParams.deltaPN
    have : (10 : ℝ) / ((5 : ℕ) : ℝ) = 2 := by norm_num
    rw [this]
    field_simp
    ring
  rw [e]
  have hα : YMEP.AlphaParams.alpha = 1 / 137.035999084 := rfl
  rw [hα]
  constructor <;> nlinarith

/-! ## Electron: `δ_e(R*)` -/

theorem logRstar_bounds : 5.3315991 < log Rstar ∧ log Rstar < 5.3315993 := by
  obtain ⟨r1, r2⟩ := Rstar_bounds
  obtain ⟨l1, l2⟩ := logR0_bounds
  have hr : 0 < Rstar := by linarith
  have a : log Rstar ≤ log 206.768380734 + (Rstar / 206.768380734 - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hr (by norm_num : (0:ℝ) < 206.768380734))
    rw [Real.log_div hr.ne' (by norm_num)] at this; linarith
  have b : log 206.768380734 - log Rstar ≤ 206.768380734 / Rstar - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 206.768380734) hr)
    rw [Real.log_div (by norm_num) hr.ne'] at this; linarith
  have c1 : 206.768380734 / Rstar ≤ 206.768380734 / 206.76838 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) r1.le
  have c2 : Rstar / 206.768380734 ≤ 206.76839 / 206.768380734 := by
    rw [div_le_div_iff_of_pos_right (by norm_num)]; exact r2.le
  norm_num at a b c1 c2
  constructor <;> linarith

theorem delta_electron_tight : 0.0011201 < delta Rstar ∧ delta Rstar < 0.0011203 := by
  obtain ⟨a1, a2⟩ := Ac_bounds
  obtain ⟨b1, b2⟩ := Bc_bounds
  obtain ⟨l1, l2⟩ := logRstar_bounds
  have hB0 : 0 < Bc := by
    have : (0:ℝ) < ((1 / 137.035999084) / (2 * 3.141593)) *
      ((1 / 137.035999084) * (1 - (1 / 137.035999084) * 3.141593 * 0.904508498)) := by norm_num
    linarith
  unfold delta
  norm_num at a1 a2 b1 b2
  constructor <;> nlinarith [mul_pos hB0 (show (0:ℝ) < log Rstar by linarith)]

/-! ## Masses `m_pred = m₀ |N + δ|` and `z = (m_pred − m_meas)/σ_eff` (Table 3) -/

/-- `m₀` with the scripts' rounded constants (`mPlStarScriptMeV`). -/
noncomputable def m0S : ℝ :=
  YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarScriptMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2)

theorem m0S_tight : 0.5104266089819 < m0S ∧ m0S < 0.5104266089822 := m0Script_tight

theorem mass_free_enc {m0 ml mh dl dh : ℝ} (N : ℕ) (rep : YMEP.StrandEq.Rep) (hm : ml < m0 ∧ m0 < mh)
    (hd : dl < YMEP.StrandEq.deltaFree N rep ∧ YMEP.StrandEq.deltaFree N rep < dh)
    (hN1 : N ≠ 1) (hnl : ¬ (N ≤ 10 ∧ YMEP.M0.stab N = .locked)) (hpos : 0 < (N : ℝ) + dl) (hml : 0 < ml) :
    ml * ((N : ℝ) + dl) < YMEP.StrandEq.massV m0 false N rep ∧ YMEP.StrandEq.massV m0 false N rep < mh * ((N : ℝ) + dh) := by
  have e : YMEP.StrandEq.massV m0 false N rep = m0 * |(N : ℝ) + YMEP.StrandEq.deltaFree N rep| := by
    simp [YMEP.StrandEq.massV, YMEP.StrandEq.deltaSlipV, hN1, hnl]
  rw [e, abs_of_pos (by linarith [hd.1])]
  obtain ⟨m1, m2⟩ := hm
  obtain ⟨d1, d2⟩ := hd
  have hm0 : 0 < m0 := by linarith
  constructor <;> nlinarith

theorem z_enc {m ml mh meas σ zl zh : ℝ} (hσ : 0 < σ) (h1 : ml < m) (h2 : m < mh)
    (hl : zl * σ + meas ≤ ml) (hh : mh ≤ zh * σ + meas) : zl < (m - meas) / σ ∧ (m - meas) / σ < zh := by
  constructor
  · rw [lt_div_iff₀ hσ]; linarith
  · rw [div_lt_iff₀ hσ]; linarith

theorem mass_tau : 1776.931042511 < YMEP.StrandEq.massV m0S false 3481 .fermion ∧ YMEP.StrandEq.massV m0S false 3481 .fermion < 1776.931042564 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := 0.2664764) (dh := 0.2664765) 3481 .fermion
    m0S_tight delta_3481 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_tau : 0.011307 < (YMEP.StrandEq.massV m0S false 3481 .fermion - 1776.93) / 0.0922 ∧
    (YMEP.StrandEq.massV m0S false 3481 .fermion - 1776.93) / 0.0922 < 0.011308 :=
  z_enc (by norm_num) (mass_tau).1 (mass_tau).2 (by norm_num) (by norm_num)

theorem mass_down : 4.703184855 < YMEP.StrandEq.massV m0S false 9 .fermion ∧ YMEP.StrandEq.massV m0S false 9 .fermion < 4.703184907 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := 0.2142235) (dh := 0.2142236) 9 .fermion
    m0S_tight delta_9 (by norm_num) (by decide) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_down : 0.045497 < (YMEP.StrandEq.massV m0S false 9 .fermion - 4.7) / 0.07 ∧
    (YMEP.StrandEq.massV m0S false 9 .fermion - 4.7) / 0.07 < 0.045499 :=
  z_enc (by norm_num) (mass_down).1 (mass_down).2 (by norm_num) (by norm_num)

theorem mass_strange : 93.483568123 < YMEP.StrandEq.massV m0S false 183 .fermion ∧ YMEP.StrandEq.massV m0S false 183 .fermion < 93.483568226 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := 0.1479129) (dh := 0.1479131) 183 .fermion
    m0S_tight delta_183 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_strange : -0.02054 < (YMEP.StrandEq.massV m0S false 183 .fermion - 93.5) / 0.8 ∧
    (YMEP.StrandEq.massV m0S false 183 .fermion - 93.5) / 0.8 < -0.020539 :=
  z_enc (by norm_num) (mass_strange).1 (mass_strange).2 (by norm_num) (by norm_num)

theorem mass_bottom : 4183.145430024 < YMEP.StrandEq.massV m0S false 8195 .fermion ∧ YMEP.StrandEq.massV m0S false 8195 .fermion < 4183.145430078 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := 0.3905937) (dh := 0.3905938) 8195 .fermion
    m0S_tight delta_8195 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_bottom : 0.020775 < (YMEP.StrandEq.massV m0S false 8195 .fermion - 4183) / 7 ∧
    (YMEP.StrandEq.massV m0S false 8195 .fermion - 4183) / 7 < 0.020776 :=
  z_enc (by norm_num) (mass_bottom).1 (mass_bottom).2 (by norm_num) (by norm_num)

theorem mass_top : 172570.492528328 < YMEP.StrandEq.massV m0S false 338091 .fermion ∧ YMEP.StrandEq.massV m0S false 338091 .fermion < 172570.492528532 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := -0.2941245) (dh := -0.2941243) 338091 .fermion
    m0S_tight delta_338091 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_top : 0.001698 < (YMEP.StrandEq.massV m0S false 338091 .fermion - 172570) / 290 ∧
    (YMEP.StrandEq.massV m0S false 338091 .fermion - 172570) / 290 < 0.001699 :=
  z_enc (by norm_num) (mass_top).1 (mass_top).2 (by norm_num) (by norm_num)

theorem mass_glueball : 2370.469364295 < YMEP.StrandEq.massV m0S false 4644 .boson ∧ YMEP.StrandEq.massV m0S false 4644 .boson < 2370.469364348 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := 0.0944155) (dh := 0.0944156) 4644 .boson
    m0S_tight delta_4644 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_glueball : 0.015645 < (YMEP.StrandEq.massV m0S false 4644 .boson - 2370) / 30 ∧
    (YMEP.StrandEq.massV m0S false 4644 .boson - 2370) / 30 < 0.015646 :=
  z_enc (by norm_num) (mass_glueball).1 (mass_glueball).2 (by norm_num) (by norm_num)

theorem mass_W : 80368.853414382 < YMEP.StrandEq.massV m0S false 157455 .boson ∧ YMEP.StrandEq.massV m0S false 157455 .boson < 80368.853414532 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := -0.7215589) (dh := -0.7215587) 157455 .boson
    m0S_tight delta_157455 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_W : -0.02606 < (YMEP.StrandEq.massV m0S false 157455 .boson - 80369.2) / 13.3 ∧
    (YMEP.StrandEq.massV m0S false 157455 .boson - 80369.2) / 13.3 < -0.026059 :=
  z_enc (by norm_num) (mass_W).1 (mass_W).2 (by norm_num) (by norm_num)

theorem mass_Z : 91188.008080151 < YMEP.StrandEq.massV m0S false 178651 .boson ∧ YMEP.StrandEq.massV m0S false 178651 .boson < 91188.008080257 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := -0.4232559) (dh := -0.4232558) 178651 .boson
    m0S_tight delta_178651 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_Z : 0.003591 < (YMEP.StrandEq.massV m0S false 178651 .boson - 91188) / 2.25 ∧
    (YMEP.StrandEq.massV m0S false 178651 .boson - 91188) / 2.25 < 0.003592 :=
  z_enc (by norm_num) (mass_Z).1 (mass_Z).2 (by norm_num) (by norm_num)

theorem mass_Higgs : 125110.37331403 < YMEP.StrandEq.massV m0S false 245109 .boson ∧ YMEP.StrandEq.massV m0S false 245109 .boson < 125110.373314155 := by
  have h := mass_free_enc (m0 := m0S) (ml := 0.5104266089819) (mh := 0.5104266089822) (dl := 0.4263357) (dh := 0.4263358) 245109 .boson
    m0S_tight delta_245109 (by norm_num) (fun h => absurd h.1 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem z_Higgs : 0.003393 < (YMEP.StrandEq.massV m0S false 245109 .boson - 125110) / 110 ∧
    (YMEP.StrandEq.massV m0S false 245109 .boson - 125110) / 110 < 0.003394 :=
  z_enc (by norm_num) (mass_Higgs).1 (mass_Higgs).2 (by norm_num) (by norm_num)

/-! ## Electron, muon, up quark, charm -/

theorem mass_electron_enc : 0.510998337 < YMEP.StrandEq.massV m0S false 1 .fermion ∧ YMEP.StrandEq.massV m0S false 1 .fermion < 0.51099844 := by
  obtain ⟨m1, m2⟩ := m0S_tight
  obtain ⟨d1, d2⟩ := delta_electron_tight
  rw [YMEP.StrandEq.mass_electron]
  have hpos : 0 < (1:ℝ) + delta Rstar := by linarith
  have e : (((1:ℕ):ℝ)) = 1 := by norm_num
  rw [abs_of_pos hpos]
  constructor <;> nlinarith

theorem z_electron : -0.106056 < (YMEP.StrandEq.massV m0S false 1 .fermion - 0.51099895) / 0.00000578 ∧
    (YMEP.StrandEq.massV m0S false 1 .fermion - 0.51099895) / 0.00000578 < -0.088235 :=
  z_enc (by norm_num) mass_electron_enc.1 mass_electron_enc.2 (by norm_num) (by norm_num)

theorem mass_muon : 105.658308059 < YMEP.StrandEq.massV m0S false 207 .fermion ∧ YMEP.StrandEq.massV m0S false 207 .fermion < 105.65830806 := by
  obtain ⟨m1, m2⟩ := m0S_tight
  have h0 : YMEP.StrandEq.deltaSlipV false 207 .fermion = 0 := YMEP.StrandEq.delta_muon_zero
  have e : YMEP.StrandEq.massV m0S false 207 .fermion = m0S * 207 := by
    unfold YMEP.StrandEq.massV
    simp only [Bool.false_eq_true, ite_false, h0]
    rw [add_zero, abs_of_pos (by norm_num)]; norm_num
  rw [e]
  constructor <;> nlinarith

theorem z_muon : -0.056674 < (YMEP.StrandEq.massV m0S false 207 .fermion - 105.6583755) / 0.00119 ∧
    (YMEP.StrandEq.massV m0S false 207 .fermion - 105.6583755) / 0.00119 < -0.056672 :=
  z_enc (by norm_num) mass_muon.1 mass_muon.2 (by norm_num) (by norm_num)

theorem mass_up : 2.157866564 < YMEP.StrandEq.massV m0S false 5 .fermion ∧ YMEP.StrandEq.massV m0S false 5 .fermion < 2.157866565 := by
  obtain ⟨m1, m2⟩ := m0S_tight
  obtain ⟨d1, d2⟩ := deltaPN_5_tight
  rw [YMEP.StrandEq.mass_up_quark]
  have hpos : 0 < ((5:ℕ):ℝ) + YMEP.StrandEq.deltaPNv 5 := by push_cast; linarith
  have e : |(5:ℝ) + YMEP.StrandEq.deltaPNv 5| = 5 + YMEP.StrandEq.deltaPNv 5 := abs_of_pos (by linarith)
  rw [e]
  constructor <;> nlinarith

theorem z_up : -0.030478 < (YMEP.StrandEq.massV m0S false 5 .fermion - 2.16) / 0.07 ∧
    (YMEP.StrandEq.massV m0S false 5 .fermion - 2.16) / 0.07 < -0.030477 :=
  z_enc (by norm_num) mass_up.1 mass_up.2 (by norm_num) (by norm_num)

theorem mass_charm : 1273.0039628 < YMEP.StrandEq.massV m0S true 1247 .fermion ∧ YMEP.StrandEq.massV m0S true 1247 .fermion < 1273.003962802 := by
  obtain ⟨m1, m2⟩ := m0S_tight
  rw [YMEP.StrandEq.mass_breather]
  unfold YMEP.Strand.charmMass
  constructor <;> push_cast <;> nlinarith

theorem z_charm : 0.000861 < (YMEP.StrandEq.massV m0S true 1247 .fermion - 1273.0) / 4.6 ∧
    (YMEP.StrandEq.massV m0S true 1247 .fermion - 1273.0) / 4.6 < 0.000862 :=
  z_enc (by norm_num) mass_charm.1 mass_charm.2 (by norm_num) (by norm_num)

/-! ## Comparison with the printed Table 3 cells (hand-typed in `tpcm_elementary.py`)

The printed `δ` cells `+0.147799` (strange), `+0.291949` (bottom), `+0.080615` (W) and the printed `z = +0.014` (bottom) are outside the
certified intervals of the v2 convention; the computed values are those of `run_output.txt`. -/

theorem table3_delta_strange_differs : YMEP.StrandEq.deltaFree 183 .fermion ≠ 0.147799 := by
  intro h; have := (delta_183).1; rw [h] at this; norm_num at this

theorem table3_delta_bottom_differs : YMEP.StrandEq.deltaFree 8195 .fermion ≠ 0.291949 := by
  intro h; have := (delta_8195).1; rw [h] at this; norm_num at this

theorem table3_delta_W_differs : YMEP.StrandEq.deltaFree 157455 .boson ≠ 0.080615 := by
  intro h; have := (delta_157455).2; rw [h] at this; norm_num at this

theorem table3_z_bottom_differs :
    (YMEP.StrandEq.massV m0S false 8195 .fermion - 4183.0) / 7 ≠ 0.014 := by
  intro h; have := (z_bottom).1; norm_num at h this; linarith

end YMEP.Slip
