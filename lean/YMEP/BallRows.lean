import YMEP.BallArith
import YMEP.CrystalParamsNumerics
import YMEP.StrandEquation
import YMEP.V2Constants
import YMEP.M0Numerics

/-!
# YMEP.BallRows — the 13 rows of Table 3 certified by ball arithmetic (independent route to `SlipNumerics`)

Statements proved, for each of the 13 rows `k`: `k_delta` (`δ_slip` to 6 decimals), `k_mass` (`m_pred` to 4 decimals), `k_z` (`z` to 3 decimals).
-/

namespace YMEP.BR

open YMEP.BA Real

def alphaQ : ℚ := 1000000000 / 137035999084

theorem alphaQ_eq : (alphaQ : ℝ) = YMEP.AlphaParams.alpha := by
  unfold alphaQ YMEP.AlphaParams.alpha; norm_num

/-- rational hints (30 digits, mpmath; soundness does not depend on them). -/
def hSqrt5 : ℚ := 2236067977499789696409173668731 / 10 ^ 30
def hSqrtAlpha : ℚ := 85424543131841220267944530359 / 10 ^ 30
def hSqrt34 : ℚ := 866025403784438646763723170752 / 10 ^ 30

def sqrt5B : Ball := sqrtB (const 5) hSqrt5
def cos2B : Ball := smul (1 / 8) (add (const 5) sqrt5B)
def xiBall : Ball := mul (const alphaQ) (sub (const 1) (mul (const alphaQ) (mul piB cos2B)))
def sqrtAlphaB : Ball := sqrtB (const alphaQ) hSqrtAlpha
def phiBall : Ball := mul (mul sqrtAlphaB (const 10)) (add (const 1) (smul (1 / 2) sqrtAlphaB))
def sqrt34B : Ball := sqrtB (const (3 / 4)) hSqrt34

theorem mem_sqrt5 : Mem (√5) sqrt5B := by
  have := mem_sqrt (mem_const 5) hSqrt5
  unfold sqrt5B
  simpa using this

theorem mem_cos2 : Mem (cos (π / 10) ^ 2) cos2B := by
  rw [YMEP.M0.cos_sq_pi_div_ten]
  unfold cos2B
  have h := mem_smul (1 / 8 : ℚ) (mem_add (mem_const 5) mem_sqrt5)
  convert h using 1
  push_cast; ring

theorem mem_xi : Mem YMEP.Lepton.xiB xiBall := by
  unfold YMEP.Lepton.xiB xiBall
  have ha : Mem YMEP.AlphaParams.alpha (const alphaQ) := by rw [← alphaQ_eq]; exact mem_const _
  have h := mem_mul ha (mem_sub (mem_const 1) (mem_mul ha (mem_mul mem_pi mem_cos2)))
  convert h using 2
  · push_cast; ring_nf

theorem mem_alpha : Mem YMEP.AlphaParams.alpha (const alphaQ) := by
  rw [← alphaQ_eq]; exact mem_const _

theorem mem_sqrtAlpha : Mem (√YMEP.AlphaParams.alpha) sqrtAlphaB := by
  unfold sqrtAlphaB; exact mem_sqrt mem_alpha hSqrtAlpha

theorem mem_phi : Mem YMEP.Crystal.phiZak phiBall := by
  unfold YMEP.Crystal.phiZak phiBall
  have h := mem_mul (mem_mul mem_sqrtAlpha (mem_const 10))
    (mem_add (mem_const 1) (mem_smul (1 / 2 : ℚ) mem_sqrtAlpha))
  convert h using 1; (try push_cast); (try ring)

theorem Rstar_tight : |YMEP.Lepton.Rstar - 206.768380734| ≤ 2e-7 := by
  open YMEP.Lepton in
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
  rwa [abs_sub_comm] at h2

def RBallT : Ball := ⟨206768380734 / 10 ^ 9, 2 / 10 ^ 7⟩

theorem mem_RT : Mem YMEP.Lepton.Rstar RBallT := by
  have := Rstar_tight
  unfold Mem RBallT
  push_cast
  norm_num at this ⊢
  exact this

def AFBall : Ball := mul (mul (inv xiBall) (inv RBallT)) sqrt34B

theorem mem_AF : Mem YMEP.Crystal.AF AFBall := by
  unfold YMEP.Crystal.AF AFBall
  have h34 : Mem (√(3 / 4 : ℝ)) sqrt34B := by
    have := mem_sqrt (mem_const (3 / 4)) hSqrt34
    unfold sqrt34B
    simpa using this
  have hxr : xiBall.r < |xiBall.c| := by decide +kernel
  have hRr : RBallT.r < |RBallT.c| := by decide +kernel
  exact mem_mul (mem_mul (mem_inv mem_xi hxr) (mem_inv mem_RT hRr)) h34

/-- `sin` with hints computed from the centre. -/
def sinAuto (B : Ball) : Ball :=
  sinB B ⌊B.c / (2 * piLo) + 1 / 2⌋
    (if |B.c - 2 * (⌊B.c / (2 * piLo) + 1 / 2⌋ : ℚ) * piLo| ≤ 2 then 0
     else if 0 < B.c - 2 * (⌊B.c / (2 * piLo) + 1 / 2⌋ : ℚ) * piLo then 1 else 2) 14

theorem mem_sinAuto {x : ℝ} {B : Ball} (hx : Mem x B) : Mem (sin x) (sinAuto B) :=
  mem_sin hx _ _ _

/-- `N · arctan(C/N)`. -/
def fNB (C : Ball) (N : ℕ) : Ball := smul N (atanB (smul (1 / N) C))

theorem mem_fN {C : ℝ} {CB : Ball} (hC : Mem C CB) (N : ℕ) :
    Mem (YMEP.PhaseSlip.fN C N) (fNB CB N) := by
  unfold YMEP.PhaseSlip.fN fNB
  have h := mem_smul (N : ℚ) (mem_atan (mem_smul (1 / N : ℚ) hC) 40)
  convert h using 2
  · simp
  · push_cast; ring_nf

/-- FREE offset `δ_vertex + δ_Friedel + sector` on balls (`K_F = 3ξ/2`, `ν = 10ξ`, `C_v = π/(20ξ)`). -/
def deltaFreeB (ξ φ A sec : Ball) (N : ℕ) : Ball :=
  let nu := smul 10 ξ
  let C := mul piB (inv (smul 20 ξ))
  let KF := smul (3 / 2) ξ
  let vertex := mul (mul nu (inv piB)) (sub (fNB C N) (fNB C 207))
  let fried := mul A (sub (sinAuto (add (smul N KF) φ)) (sinAuto (add (smul 207 KF) φ)))
  add (add vertex fried) sec

theorem mem_deltaSlip {ξ φ A sec : ℝ} {ξB φB AB secB : Ball}
    (hξ : Mem ξ ξB) (hφ : Mem φ φB) (hA : Mem A AB) (hs : Mem sec secB) (N : ℕ)
    (h1 : (smul 20 ξB).r < |(smul 20 ξB).c|) (h2 : piB.r < |piB.c|) :
    Mem (YMEP.PhaseSlip.deltaSlip 10 ξ A (1.5 * ξ) φ sec N) (deltaFreeB ξB φB AB secB N) := by
  unfold YMEP.PhaseSlip.deltaSlip YMEP.PhaseSlip.deltaVertex YMEP.PhaseSlip.deltaFriedel
    YMEP.PhaseSlip.nu YMEP.PhaseSlip.Cv deltaFreeB
  simp only []
  have hnu : Mem (10 * ξ) (smul 10 ξB) := by
    have := mem_smul (10 : ℚ) hξ; simpa using this
  have h20 : Mem (2 * 10 * ξ) (smul 20 ξB) := by
    have := mem_smul (20 : ℚ) hξ
    convert this using 1; push_cast; ring
  have hC : Mem (π / (2 * 10 * ξ)) (mul piB (inv (smul 20 ξB))) := by
    have := mem_mul mem_pi (mem_inv h20 h1)
    rwa [← div_eq_mul_one_div] at this
  have hKF : Mem (1.5 * ξ) (smul (3 / 2) ξB) := by
    have := mem_smul (3 / 2 : ℚ) hξ
    convert this using 1; (try push_cast); (try norm_num)
  have hpi : Mem (1 / π) (inv piB) := mem_inv mem_pi h2
  have hv := mem_mul (mem_mul hnu hpi) (mem_sub (mem_fN hC N) (mem_fN hC 207))
  have hN : Mem ((1.5 * ξ) * (N : ℝ) + φ) (add (smul N (smul (3 / 2) ξB)) φB) := by
    have := mem_add (mem_smul (N : ℚ) hKF) hφ
    convert this using 1; (try push_cast); (try ring)
  have h207 : Mem ((1.5 * ξ) * ((207 : ℕ) : ℝ) + φ) (add (smul (207 : ℕ) (smul (3 / 2) ξB)) φB) := by
    have := mem_add (mem_smul ((207 : ℕ) : ℚ) hKF) hφ
    convert this using 1; (try push_cast); (try ring)
  have hf := mem_mul hA (mem_sub (mem_sinAuto hN) (mem_sinAuto h207))
  have := mem_add (mem_add hv hf) hs
  convert this using 1; (try push_cast); (try ring)

/-! ### Electron offset and `m₀` -/

def log10B : Ball := ofBounds (2302585091 / 10 ^ 9) (2302585094 / 10 ^ 9)

theorem mem_log10 : Mem (Real.log 10) log10B := by
  obtain ⟨a, b⟩ := YMEP.Lepton.log10_bounds
  apply mem_ofBounds <;> push_cast <;> norm_num <;> linarith

def logRB : Ball := ofBounds (533159923 / 10 ^ 8 - 1 / 10 ^ 9) (533159924 / 10 ^ 8 + 1 / 10 ^ 9)

theorem mem_logR : Mem (Real.log YMEP.Lepton.Rstar) logRB := by
  obtain ⟨a, b⟩ := YMEP.Lepton.logR0_bounds
  have hR := YMEP.Lepton.Rstar_mem
  have hl := YMEP.Lepton.abs_log_sub_log_le (a := YMEP.Lepton.Rstar) (b := 206.768380734) hR.1 (by norm_num)
  have ht := Rstar_tight
  have h3 : |Real.log YMEP.Lepton.Rstar - Real.log 206.768380734| ≤ 1e-9 := by
    refine hl.trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  rw [abs_le] at h3
  apply mem_ofBounds <;> push_cast <;> norm_num <;> linarith [h3.1, h3.2]

def apiCB : Ball := mul (const alphaQ) (inv (smul 2 piB))

theorem mem_apiC : Mem YMEP.Lepton.apiC apiCB := by
  unfold YMEP.Lepton.apiC apiCB
  have h2 : (smul 2 piB).r < |(smul 2 piB).c| := by decide +kernel
  have := mem_mul mem_alpha (mem_inv (mem_smul (2 : ℚ) mem_pi) h2)
  convert this using 1; (try push_cast); (try ring)

def deltaEB : Ball :=
  let Bc := mul apiCB xiBall
  let Ac := add apiCB (mul (mul Bc (mul log10B (inv (smul 2 piB)))) (const (1 - 1 / 207)))
  sub Ac (mul Bc logRB)

theorem mem_deltaE : Mem (YMEP.Lepton.delta YMEP.Lepton.Rstar) deltaEB := by
  have h2 : (smul 2 piB).r < |(smul 2 piB).c| := by decide +kernel
  have hBc : Mem YMEP.Lepton.Bc (mul apiCB xiBall) := by
    unfold YMEP.Lepton.Bc; exact mem_mul mem_apiC mem_xi
  have hAc : Mem YMEP.Lepton.Ac (add apiCB (mul (mul (mul apiCB xiBall) (mul log10B (inv (smul 2 piB)))) (const (1 - 1 / 207)))) := by
    have hl := mem_mul mem_log10 (mem_inv (mem_smul (2 : ℚ) mem_pi) h2)
    have := mem_add mem_apiC (mem_mul (mem_mul hBc hl) (mem_const (1 - 1 / 207)))
    unfold YMEP.Lepton.Ac
    convert this using 1
    unfold YMEP.Lepton.Bc
    push_cast
    ring
  unfold YMEP.Lepton.delta deltaEB
  exact mem_sub hAc (mem_mul hBc mem_logR)

/-- Newton iteration for a rational square root hint (rounded to `10⁻⁴⁰`; soundness never depends on it). -/
def ratSqrtAux (x : ℚ) : ℕ → ℚ → ℚ
  | 0, s => s
  | n + 1, s => ratSqrtAux x n (((s + x / s) / 2 * 10 ^ 40).floor / 10 ^ 40)

def ratSqrt (x : ℚ) : ℚ := if 0 < x then ratSqrtAux x 200 (x + 1) else 1

def sqrtA (A : Ball) : Ball := sqrtB A (ratSqrt A.c)

theorem mem_sqrtA {x : ℝ} {A : Ball} (hx : Mem x A) : Mem (Real.sqrt x) (sqrtA A) := mem_sqrt hx _

def qMplArg : ℚ := (1054571817 / 10 ^ 9 / 10 ^ 34) * 299792458 / (667430 / 10 ^ 5 / 10 ^ 11)
def evMeV : ℚ := (178266192 / 10 ^ 8 / 10 ^ 36) * 10 ^ 6

def MplB : Ball := sqrtA (const qMplArg)
def s8B : Ball := sqrtA (smul 8 piB)
def MstarB : Ball := mul (mul MplB (inv (const evMeV))) (inv s8B)

theorem mem_Mstar : Mem YMEP.V2Constants.mPlStarScriptMeV MstarB := by
  unfold YMEP.V2Constants.mPlStarScriptMeV YMEP.V2Constants.mPlStarWith MstarB MplB s8B
  have e1 : ((qMplArg : ℚ) : ℝ) = YMEP.V2Constants.hbarScript * YMEP.V2Constants.cLight / YMEP.V2Constants.Gnewton := by
    unfold qMplArg YMEP.V2Constants.hbarScript YMEP.V2Constants.cLight YMEP.V2Constants.Gnewton; norm_num
  have e2 : ((evMeV : ℚ) : ℝ) = YMEP.V2Constants.eVkgScript * 1e6 := by
    unfold evMeV YMEP.V2Constants.eVkgScript; norm_num
  have hMpl := mem_sqrtA (mem_const qMplArg)
  rw [e1] at hMpl
  have h8 := mem_sqrtA (mem_smul (8 : ℚ) mem_pi)
  have hr1 : (const evMeV).r < |(const evMeV).c| := by decide +kernel
  have hr2 : s8B.r < |s8B.c| := by decide +kernel
  have := mem_mul (mem_mul hMpl (mem_inv (mem_const evMeV) hr1)) (mem_inv h8 hr2)
  rw [e2] at this
  convert this using 1; (try push_cast); (try ring)

def m0B : Ball :=
  mul (mul (mul (const (1000 / 15)) MstarB) (const (alphaQ ^ 11)))
    (add (const 1) (mul (mul (const alphaQ) cos2B) (add (const 1) (mul (const alphaQ) (const (1 - 11))))))

/-- `m₀` of the scripts. -/
noncomputable def m0S : ℝ :=
  YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarScriptMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2)

theorem mem_m0S : Mem m0S m0B := by
  unfold m0S YMEP.M0.m0Formula m0B
  have ha := mem_alpha
  have h11 : Mem (YMEP.AlphaParams.alpha ^ 11) (const (alphaQ ^ 11)) := by
    rw [← alphaQ_eq]
    have := mem_const (alphaQ ^ 11)
    push_cast at this
    exact this
  have h := mem_mul (mem_mul (mem_mul (mem_const (1000 / 15)) mem_Mstar) h11)
    (mem_add (mem_const 1) (mem_mul (mem_mul ha mem_cos2)
      (mem_add (mem_const 1) (mem_mul ha (mem_const (1 - 11))))))
  convert h using 1; (try push_cast); (try ring)

theorem bound_of_mem {x : ℝ} {B : Ball} (h : Mem x B) {q e : ℚ} (hq : |B.c - q| + B.r ≤ e) :
    |x - q| ≤ e := by
  have h1 : |x - (B.c : ℝ)| ≤ B.r := h
  have h2 : |(B.c : ℝ) - q| + B.r ≤ e := by exact_mod_cast hq
  calc |x - (q : ℝ)| = |(x - B.c) + (B.c - q)| := by ring_nf
    _ ≤ |x - B.c| + |(B.c : ℝ) - q| := abs_add_le _ _
    _ ≤ e := by linarith

/-! ### Bridges -/

def secBosonB : Ball := mul (const (-3 / 4)) (inv (smul 2 piB))

def pnB (N : ℕ) : Ball :=
  mul (mul (smul (-2) (inv piB)) (atanB (const (10 / N)))) (add (const 1) (mul (const alphaQ) (add (const 10) piB)))

def relQ : ℚ := (1 / 2) * ((15 / 10 ^ 16) / (667430 / 10 ^ 5 / 10 ^ 11))

theorem mem_abs_pos {x : ℝ} {B : Ball} (h : Mem x B) (hp : 0 < B.c - B.r) : Mem |x| B := by
  have h' : |x - (B.c : ℝ)| ≤ B.r := h
  have hp' : (0 : ℝ) < B.c - B.r := by exact_mod_cast hp
  have : 0 ≤ x := by have := (abs_le.mp h').1; linarith
  rwa [abs_of_nonneg this]

theorem mem_secBoson : Mem (YMEP.StrandEq.sectorOf .boson) secBosonB := by
  have h2 : (smul 2 piB).r < |(smul 2 piB).c| := by decide +kernel
  have := mem_mul (mem_const (-3 / 4)) (mem_inv (mem_smul (2 : ℚ) mem_pi) h2)
  unfold YMEP.StrandEq.sectorOf secBosonB
  rw [YMEP.AlphaParams.phiBoson_ten]
  convert this using 1; (try push_cast); (try ring)

theorem mem_sectorF : Mem (YMEP.StrandEq.sectorOf .fermion) (const 0) := by
  simp [YMEP.StrandEq.sectorOf, Mem, const]

theorem mem_deltaFree {rep : YMEP.StrandEq.Rep} {secB : Ball} (hs : Mem (YMEP.StrandEq.sectorOf rep) secB) (N : ℕ) :
    Mem (YMEP.StrandEq.deltaFree N rep) (deltaFreeB xiBall phiBall AFBall secB N) := by
  have h1 : (smul 20 xiBall).r < |(smul 20 xiBall).c| := by decide +kernel
  have h2 : piB.r < |piB.c| := by decide +kernel
  have := mem_deltaSlip mem_xi mem_phi mem_AF hs N h1 h2
  unfold YMEP.StrandEq.deltaFree
  rwa [abs_of_nonneg (Nat.cast_nonneg N)]

theorem dsv_free (N : ℕ) (rep : YMEP.StrandEq.Rep) (h1 : N ≠ 1) (h2 : ¬ (N ≤ 10 ∧ YMEP.M0.stab N = .locked)) :
    YMEP.StrandEq.deltaSlipV false N rep = YMEP.StrandEq.deltaFree N rep := by
  simp [YMEP.StrandEq.deltaSlipV, h1, h2]

theorem dsv_one (rep : YMEP.StrandEq.Rep) : YMEP.StrandEq.deltaSlipV false 1 rep = YMEP.Lepton.delta YMEP.Lepton.Rstar := by
  simp [YMEP.StrandEq.deltaSlipV]

theorem dsv_five : YMEP.StrandEq.deltaSlipV false 5 .fermion = YMEP.StrandEq.deltaPNv 5 := by
  have h : YMEP.M0.stab 5 = .locked := YMEP.M0.up_quark_locked
  simp [YMEP.StrandEq.deltaSlipV, h]

theorem mem_pnv : Mem (YMEP.StrandEq.deltaPNv 5) (pnB 5) := by
  have := mem_mul (mem_mul (mem_smul (-2 : ℚ) (mem_inv mem_pi (by decide +kernel)))
    (mem_atan (mem_const (10 / 5)) 40))
    (mem_add (mem_const 1) (mem_mul mem_alpha (mem_add (mem_const 10) mem_pi)))
  unfold YMEP.StrandEq.deltaPNv YMEP.AlphaParams.deltaPN pnB
  convert this using 1; (try push_cast); (try ring_nf)

/-! ### Mass, `σ_eff`, `z` -/

def massStdB (N : ℕ) (dB : Ball) : Ball := mul m0B (add (const N) dB)

theorem mem_mass_std {N : ℕ} {rep : YMEP.StrandEq.Rep} {dB : Ball}
    (hd : Mem (YMEP.StrandEq.deltaSlipV false N rep) dB) (hp : 0 < (N : ℚ) + dB.c - (0 + dB.r)) :
    Mem (YMEP.StrandEq.massV m0S false N rep) (massStdB N dB) := by
  unfold YMEP.StrandEq.massV massStdB
  simp only [Bool.false_eq_true, ite_false]
  have h := mem_add (mem_const (N : ℚ)) hd
  have hp' : 0 < (add (const (N : ℚ)) dB).c - (add (const (N : ℚ)) dB).r := by
    simpa [add, const] using hp
  have := mem_mul mem_m0S (mem_abs_pos (by simpa using h) hp')
  convert this using 2

def breatherB (N : ℕ) : Ball := mul (const (2 * N)) m0B

theorem mem_mass_breather (N : ℕ) (rep : YMEP.StrandEq.Rep) :
    Mem (YMEP.StrandEq.massV m0S true N rep) (breatherB N) := by
  unfold YMEP.StrandEq.massV breatherB
  simp only [ite_true]
  have := mem_mul (mem_const (2 * (N : ℚ))) mem_m0S
  convert this using 1; (try push_cast); (try ring)

def sigStdB (unc Nt : ℚ) : Ball :=
  sqrtA (add (const (unc ^ 2)) (mul (mul (mul (const relQ) m0B) (const Nt)) (mul (mul (const relQ) m0B) (const Nt))))

theorem mem_sigStd (unc Nt : ℚ) :
    Mem (YMEP.Strand.sigmaEff unc ((relQ : ℝ) * m0S) Nt) (sigStdB unc Nt) := by
  unfold YMEP.Strand.sigmaEff sigStdB
  have hs := mem_mul (mem_mul (mem_const relQ) mem_m0S) (mem_const Nt)
  have := mem_sqrtA (mem_add (mem_const (unc ^ 2)) (mem_mul hs hs))
  convert this using 2; (try push_cast); (try ring)

def sigElecB (unc : ℚ) : Ball :=
  sqrtA (add (add (const (unc ^ 2)) (mul (mul (mul (const relQ) m0B) (const 1)) (mul (mul (const relQ) m0B) (const 1))))
    (mul (mul (mul apiCB apiCB) m0B) (mul (mul apiCB apiCB) m0B)))

theorem mem_sigElec (unc : ℚ) :
    Mem (YMEP.Strand.sigmaEffE unc ((relQ : ℝ) * m0S) 1 (YMEP.AlphaParams.sigmaTh YMEP.AlphaParams.alpha m0S)) (sigElecB unc) := by
  unfold YMEP.Strand.sigmaEffE sigElecB YMEP.AlphaParams.sigmaTh
  have hs := mem_mul (mem_mul (mem_const relQ) mem_m0S) (mem_const 1)
  have ht := mem_mul (mem_mul mem_apiC mem_apiC) mem_m0S
  have := mem_sqrtA (mem_add (mem_add (mem_const (unc ^ 2)) (mem_mul hs hs)) (mem_mul ht ht))
  convert this using 2; (try push_cast); (try ring_nf)
  unfold YMEP.Lepton.apiC
  ring

def zStdB (P S : Ball) (meas : ℚ) : Ball := mul (sub P (const meas)) (inv S)

theorem mem_zStd {pred σ : ℝ} {P S : Ball} (hp : Mem pred P) (hs : Mem σ S) (hr : S.r < |S.c|) (meas : ℚ) :
    Mem ((pred - meas) / σ) (zStdB P S meas) := by
  unfold zStdB
  have := mem_mul (mem_sub hp (mem_const meas)) (mem_inv hs hr)
  convert this using 1
  rw [div_eq_mul_one_div]

/-! ### The 13 rows (values of `particles.c`: 6 decimals for `δ`, 4 for `m_pred`, 3 for `z`) -/

theorem electron_mem : Mem (YMEP.StrandEq.deltaSlipV false 1 .fermion) (deltaEB) := by
  rw [dsv_one .fermion]; exact mem_deltaE

theorem electron_delta : |YMEP.StrandEq.deltaSlipV false 1 .fermion - ((1120 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem electron_mem (by decide +kernel)

theorem electron_mass : |YMEP.StrandEq.massV m0S false 1 .fermion - ((5110 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std electron_mem (by decide +kernel)) (by decide +kernel)

theorem electron_z : |(YMEP.StrandEq.massV m0S false 1 .fermion - ((51099895/10^8 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEffE ((15/10^11 : ℚ) : ℝ) ((relQ : ℝ) * m0S) 1 (YMEP.AlphaParams.sigmaTh YMEP.AlphaParams.alpha m0S)) - ((-98 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std electron_mem (by decide +kernel)) (mem_sigElec (15/10^11 : ℚ)) (by decide +kernel) (51099895/10^8 : ℚ))
    (by decide +kernel)

theorem muon_mem : Mem (YMEP.StrandEq.deltaSlipV false 207 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 207) := by
  rw [dsv_free 207 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 207

theorem muon_delta : |YMEP.StrandEq.deltaSlipV false 207 .fermion - ((0 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem muon_mem (by decide +kernel)

theorem muon_mass : |YMEP.StrandEq.massV m0S false 207 .fermion - ((1056583 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std muon_mem (by decide +kernel)) (by decide +kernel)

theorem muon_z : |(YMEP.StrandEq.massV m0S false 207 .fermion - ((1056583745/10^7 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((24/10^7 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((207 : ℚ) : ℝ)) - ((-56 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std muon_mem (by decide +kernel)) (mem_sigStd (24/10^7 : ℚ) 207) (by decide +kernel) (1056583745/10^7 : ℚ))
    (by decide +kernel)

theorem tau_mem : Mem (YMEP.StrandEq.deltaSlipV false 3481 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 3481) := by
  rw [dsv_free 3481 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3481

theorem tau_delta : |YMEP.StrandEq.deltaSlipV false 3481 .fermion - ((266476 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem tau_mem (by decide +kernel)

theorem tau_mass : |YMEP.StrandEq.massV m0S false 3481 .fermion - ((17769310 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std tau_mem (by decide +kernel)) (by decide +kernel)

theorem tau_z : |(YMEP.StrandEq.massV m0S false 3481 .fermion - ((177693/100 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((9/100 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((3481 : ℚ) : ℝ)) - ((11 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std tau_mem (by decide +kernel)) (mem_sigStd (9/100 : ℚ) 3481) (by decide +kernel) (177693/100 : ℚ))
    (by decide +kernel)

theorem up_mem : Mem (YMEP.StrandEq.deltaSlipV false 5 .fermion) (pnB 5) := by
  rw [dsv_five]; exact mem_pnv

theorem up_delta : |YMEP.StrandEq.deltaSlipV false 5 .fermion - ((-772425 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem up_mem (by decide +kernel)

theorem up_mass : |YMEP.StrandEq.massV m0S false 5 .fermion - ((21579 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std up_mem (by decide +kernel)) (by decide +kernel)

theorem up_z : |(YMEP.StrandEq.massV m0S false 5 .fermion - ((216/100 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((7/100 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((5 : ℚ) : ℝ)) - ((-30 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std up_mem (by decide +kernel)) (mem_sigStd (7/100 : ℚ) 5) (by decide +kernel) (216/100 : ℚ))
    (by decide +kernel)

theorem down_mem : Mem (YMEP.StrandEq.deltaSlipV false 9 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 9) := by
  rw [dsv_free 9 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 9

theorem down_delta : |YMEP.StrandEq.deltaSlipV false 9 .fermion - ((214224 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem down_mem (by decide +kernel)

theorem down_mass : |YMEP.StrandEq.massV m0S false 9 .fermion - ((47032 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std down_mem (by decide +kernel)) (by decide +kernel)

theorem down_z : |(YMEP.StrandEq.massV m0S false 9 .fermion - ((470/100 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((7/100 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((9 : ℚ) : ℝ)) - ((45 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std down_mem (by decide +kernel)) (mem_sigStd (7/100 : ℚ) 9) (by decide +kernel) (470/100 : ℚ))
    (by decide +kernel)

theorem strange_mem : Mem (YMEP.StrandEq.deltaSlipV false 183 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 183) := by
  rw [dsv_free 183 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 183

theorem strange_delta : |YMEP.StrandEq.deltaSlipV false 183 .fermion - ((147913 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem strange_mem (by decide +kernel)

theorem strange_mass : |YMEP.StrandEq.massV m0S false 183 .fermion - ((934836 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std strange_mem (by decide +kernel)) (by decide +kernel)

theorem strange_z : |(YMEP.StrandEq.massV m0S false 183 .fermion - ((935/10 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((8/10 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((183 : ℚ) : ℝ)) - ((-21 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std strange_mem (by decide +kernel)) (mem_sigStd (8/10 : ℚ) 183) (by decide +kernel) (935/10 : ℚ))
    (by decide +kernel)

theorem charm_mass : |YMEP.StrandEq.massV m0S true 1247 .fermion - ((12730040 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_breather 1247 .fermion) (by decide +kernel)

theorem charm_z : |(YMEP.StrandEq.massV m0S true 1247 .fermion - ((1273 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((46/10 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((2 * 1247 : ℚ) : ℝ)) - ((1 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_breather 1247 .fermion) (mem_sigStd (46/10 : ℚ) (2 * 1247)) (by decide +kernel) (1273 : ℚ))
    (by decide +kernel)

theorem glueball_mem : Mem (YMEP.StrandEq.deltaSlipV false 4644 .boson) (deltaFreeB xiBall phiBall AFBall secBosonB 4644) := by
  rw [dsv_free 4644 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4644

theorem glueball_delta : |YMEP.StrandEq.deltaSlipV false 4644 .boson - ((94416 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem glueball_mem (by decide +kernel)

theorem glueball_mass : |YMEP.StrandEq.massV m0S false 4644 .boson - ((23704694 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std glueball_mem (by decide +kernel)) (by decide +kernel)

theorem glueball_z : |(YMEP.StrandEq.massV m0S false 4644 .boson - ((2370 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((30 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((4644 : ℚ) : ℝ)) - ((16 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std glueball_mem (by decide +kernel)) (mem_sigStd (30 : ℚ) 4644) (by decide +kernel) (2370 : ℚ))
    (by decide +kernel)

theorem bottom_mem : Mem (YMEP.StrandEq.deltaSlipV false 8195 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 8195) := by
  rw [dsv_free 8195 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8195

theorem bottom_delta : |YMEP.StrandEq.deltaSlipV false 8195 .fermion - ((390594 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem bottom_mem (by decide +kernel)

theorem bottom_mass : |YMEP.StrandEq.massV m0S false 8195 .fermion - ((41831454 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std bottom_mem (by decide +kernel)) (by decide +kernel)

theorem bottom_z : |(YMEP.StrandEq.massV m0S false 8195 .fermion - ((4183 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((7 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((8195 : ℚ) : ℝ)) - ((21 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std bottom_mem (by decide +kernel)) (mem_sigStd (7 : ℚ) 8195) (by decide +kernel) (4183 : ℚ))
    (by decide +kernel)

theorem top_mem : Mem (YMEP.StrandEq.deltaSlipV false 338091 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 338091) := by
  rw [dsv_free 338091 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338091

theorem top_delta : |YMEP.StrandEq.deltaSlipV false 338091 .fermion - ((-294124 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem top_mem (by decide +kernel)

theorem top_mass : |YMEP.StrandEq.massV m0S false 338091 .fermion - ((1725704925 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std top_mem (by decide +kernel)) (by decide +kernel)

theorem top_z : |(YMEP.StrandEq.massV m0S false 338091 .fermion - ((172570 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((290 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((338091 : ℚ) : ℝ)) - ((2 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std top_mem (by decide +kernel)) (mem_sigStd (290 : ℚ) 338091) (by decide +kernel) (172570 : ℚ))
    (by decide +kernel)

theorem W_mem : Mem (YMEP.StrandEq.deltaSlipV false 157455 .boson) (deltaFreeB xiBall phiBall AFBall secBosonB 157455) := by
  rw [dsv_free 157455 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157455

theorem W_delta : |YMEP.StrandEq.deltaSlipV false 157455 .boson - ((-721559 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem W_mem (by decide +kernel)

theorem W_mass : |YMEP.StrandEq.massV m0S false 157455 .boson - ((803688534 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std W_mem (by decide +kernel)) (by decide +kernel)

theorem W_z : |(YMEP.StrandEq.massV m0S false 157455 .boson - ((803692/10 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((133/10 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((157455 : ℚ) : ℝ)) - ((-26 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std W_mem (by decide +kernel)) (mem_sigStd (133/10 : ℚ) 157455) (by decide +kernel) (803692/10 : ℚ))
    (by decide +kernel)

theorem Z_mem : Mem (YMEP.StrandEq.deltaSlipV false 178651 .boson) (deltaFreeB xiBall phiBall AFBall secBosonB 178651) := by
  rw [dsv_free 178651 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178651

theorem Z_delta : |YMEP.StrandEq.deltaSlipV false 178651 .boson - ((-423256 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem Z_mem (by decide +kernel)

theorem Z_mass : |YMEP.StrandEq.massV m0S false 178651 .boson - ((911880081 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std Z_mem (by decide +kernel)) (by decide +kernel)

theorem Z_z : |(YMEP.StrandEq.massV m0S false 178651 .boson - ((91188 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((2 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((178651 : ℚ) : ℝ)) - ((4 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std Z_mem (by decide +kernel)) (mem_sigStd (2 : ℚ) 178651) (by decide +kernel) (91188 : ℚ))
    (by decide +kernel)

theorem Higgs_mem : Mem (YMEP.StrandEq.deltaSlipV false 245109 .boson) (deltaFreeB xiBall phiBall AFBall secBosonB 245109) := by
  rw [dsv_free 245109 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245109

theorem Higgs_delta : |YMEP.StrandEq.deltaSlipV false 245109 .boson - ((426336 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem Higgs_mem (by decide +kernel)

theorem Higgs_mass : |YMEP.StrandEq.massV m0S false 245109 .boson - ((1251103733 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std Higgs_mem (by decide +kernel)) (by decide +kernel)

theorem Higgs_z : |(YMEP.StrandEq.massV m0S false 245109 .boson - ((125110 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((110 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((245109 : ℚ) : ℝ)) - ((3 / 1000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 4 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std Higgs_mem (by decide +kernel)) (mem_sigStd (110 : ℚ) 245109) (by decide +kernel) (125110 : ℚ))
    (by decide +kernel)

end YMEP.BR
