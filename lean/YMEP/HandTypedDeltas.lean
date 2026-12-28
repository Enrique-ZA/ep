import YMEP.BallRows

/-!
# YMEP.HandTypedDeltas — can the hand-typed `δ_slip` cells of Table 3 be reproduced in Lean?

The cells `δ(strange) = +0.147799`, `δ(bottom) = +0.291949`, `δ(W) = +0.080615` of `pre-draft v2` (Table 3, Table C1) do not follow from the
v2 strand tension `ξ = α(1 − απ cos²(π/10))` (`BallRows.strange_delta`, `bottom_delta`, `W_delta`: `0.147913`, `0.390594`, `−0.721559`).

Result: the three cells are **reproduced** to 6 decimals by the §5.3 formulas at `ξ = α(1 − απ)` (strange) and `ξ = α` (bottom, W); they are therefore
values of other `ξ` conventions, **not** of the v2 `ξ`; the v2 table's own `m_pred` column belongs to the v2 `ξ`.

Statements proved: `strange_c_pi`, `bottom_c_zero`, `W_c_zero` (for every fixed point `R` of the lepton closure at that `ξ`).
-/

namespace YMEP.HandTyped

open YMEP.BA YMEP.BR Real

/-- `δ_e(R; ξ) = A_c(ξ) − B_c(ξ) ln R` with `α/(2π)` and the boundary-entanglement term, for an arbitrary `ξ`. -/
noncomputable def deltaE (ξ R : ℝ) : ℝ :=
  YMEP.Lepton.apiC + YMEP.Lepton.apiC * ξ * (Real.log 10 / (2 * π)) * (1 - 1 / 207) - YMEP.Lepton.apiC * ξ * Real.log R

theorem deltaE_xiB (R : ℝ) : deltaE YMEP.Lepton.xiB R = YMEP.Lepton.delta R := by
  unfold deltaE YMEP.Lepton.delta YMEP.Lepton.Ac YMEP.Lepton.Bc; ring

def deltaEBg (ξB logRB : Ball) : Ball :=
  let Bc := mul apiCB ξB
  sub (add apiCB (mul (mul Bc (mul log10B (inv (smul 2 piB)))) (const (1 - 1 / 207)))) (mul Bc logRB)

theorem mem_deltaEg {ξ R : ℝ} {ξB logRB : Ball} (hξ : Mem ξ ξB) (hl : Mem (Real.log R) logRB) :
    Mem (deltaE ξ R) (deltaEBg ξB logRB) := by
  have h2 : (smul 2 piB).r < |(smul 2 piB).c| := by decide +kernel
  have hBc := mem_mul mem_apiC hξ
  have hlg := mem_mul mem_log10 (mem_inv (mem_smul (2 : ℚ) mem_pi) h2)
  have hAc := mem_add mem_apiC (mem_mul (mem_mul hBc hlg) (mem_const (1 - 1 / 207)))
  have := mem_sub hAc (mem_mul hBc hl)
  unfold deltaE deltaEBg
  convert this using 1; (try push_cast); (try ring)

def R0Q : ℚ := 206768380734 / 10 ^ 9
def logR0B : Ball := ofBounds (533159923 / 10 ^ 8) (533159924 / 10 ^ 8)

theorem mem_logR0 : Mem (Real.log 206.768380734) logR0B := by
  obtain ⟨a, b⟩ := YMEP.Lepton.logR0_bounds
  apply mem_ofBounds <;> push_cast <;> norm_num <;> linarith

/-- `log R` from a ball for `R` (`R ≥ 200`). -/
def logRfrom (RB : Ball) : Ball := ⟨logR0B.c, logR0B.r + (|RB.c - R0Q| + RB.r) / 200⟩

theorem mem_logRfrom {R : ℝ} {RB : Ball} (hR : Mem R RB) (h200 : 200 ≤ R) : Mem (Real.log R) (logRfrom RB) := by
  have hl := YMEP.Lepton.abs_log_sub_log_le (a := R) (b := 206.768380734) h200 (by norm_num)
  have h0 := mem_logR0
  have hR' : |R - (RB.c : ℝ)| ≤ RB.r := hR
  have h0' : |Real.log 206.768380734 - (logR0B.c : ℝ)| ≤ logR0B.r := h0
  have hRR : |R - 206.768380734| ≤ |(RB.c : ℝ) - R0Q| + RB.r := by
    have e : (R0Q : ℝ) = 206.768380734 := by unfold R0Q; norm_num
    calc |R - 206.768380734| = |(R - RB.c) + (RB.c - (R0Q : ℝ))| := by rw [e]; ring_nf
      _ ≤ |R - RB.c| + |(RB.c : ℝ) - R0Q| := abs_add_le _ _
      _ ≤ _ := by linarith
  unfold Mem logRfrom
  push_cast
  calc |Real.log R - logR0B.c| = |(Real.log R - Real.log 206.768380734) + (Real.log 206.768380734 - logR0B.c)| := by ring_nf
    _ ≤ |Real.log R - Real.log 206.768380734| + |Real.log 206.768380734 - (logR0B.c : ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      have : |Real.log R - Real.log 206.768380734| ≤ (|(RB.c : ℝ) - R0Q| + RB.r) / 200 := by
        refine hl.trans ?_; gcongr
      linarith

/-- one bootstrap step: `R = 207 / (1 + δ_e(R; ξ))`. -/
def stepB (ξB RB : Ball) : Ball :=
  let D := add (const 1) (deltaEBg ξB (logRfrom RB))
  if D.r < |D.c| then mul (const 207) (inv D) else ⟨R0Q, 10⟩

theorem mem_step {ξ R : ℝ} {ξB RB : Ball} (hξ : Mem ξ ξB) (hR : Mem R RB) (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE ξ R)) : Mem R (stepB ξB RB) := by
  unfold stepB
  dsimp only
  split_ifs with hD
  · have hd := mem_add (mem_const 1) (mem_deltaEg hξ (mem_logRfrom hR h200))
    have := mem_mul (mem_const 207) (mem_inv hd hD)
    conv_lhs => rw [hfix]
    convert this using 1; (try push_cast); (try ring)
  · have e : (R0Q : ℝ) = 206.768380734 := by unfold R0Q; norm_num
    unfold Mem
    push_cast
    rw [e, abs_le]; constructor <;> linarith

def RB0 : Ball := ⟨R0Q, 10⟩

theorem mem_RB0 {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) : Mem R RB0 := by
  have e : (R0Q : ℝ) = 206.768380734 := by unfold R0Q; norm_num
  unfold Mem RB0
  push_cast
  rw [e, abs_le]; constructor <;> linarith

/-- enclosure of the closure fixed point at an arbitrary `ξ` (three steps). -/
def RalphaB (ξB : Ball) : Ball := stepB ξB (stepB ξB (stepB ξB RB0))

theorem mem_Ralpha {ξ R : ℝ} {ξB : Ball} (hξ : Mem ξ ξB) (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE ξ R)) : Mem R (RalphaB ξB) :=
  mem_step hξ (mem_step hξ (mem_step hξ (mem_RB0 h200 h210) h200 h210 hfix) h200 h210 hfix) h200 h210 hfix

/-- `A_F = (1/ξ)(1/R)√(3/4)` at an arbitrary `ξ`, `R`. -/
def AFgB (ξB RB : Ball) : Ball := mul (mul (inv ξB) (inv RB)) sqrt34B

theorem mem_AFg {ξ R : ℝ} {ξB RB : Ball} (hξ : Mem ξ ξB) (hR : Mem R RB)
    (h1 : ξB.r < |ξB.c|) (h2 : RB.r < |RB.c|) :
    Mem ((1 / ξ) * (1 / R) * √(3 / 4)) (AFgB ξB RB) := by
  have h34 : Mem (√(3 / 4 : ℝ)) sqrt34B := by
    have := mem_sqrt (mem_const (3 / 4)) hSqrt34
    unfold sqrt34B
    simpa using this
  exact mem_mul (mem_mul (mem_inv hξ h1) (mem_inv hR h2)) h34

/-! ### The three cells -/

theorem mem_zero : Mem (0 : ℝ) (const 0) := by simp [Mem, const]

def xiAlphaB : Ball := const alphaQ
def xiPiB : Ball := mul (const alphaQ) (sub (const 1) (mul (const alphaQ) piB))

theorem mem_xiAlpha : Mem YMEP.AlphaParams.alpha xiAlphaB := mem_alpha
theorem mem_xiPi : Mem (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) xiPiB := by
  unfold YMEP.AlphaParams.xi xiPiB
  exact mem_mul mem_alpha (mem_sub (mem_const 1) (mem_mul mem_alpha mem_pi))

/-- the full offset `δ_vertex + δ_Friedel + sector` at a general `ξ` and `R`. -/
noncomputable def deltaAt (ξ R sec : ℝ) (N : ℕ) : ℝ :=
  YMEP.PhaseSlip.deltaSlip 10 ξ ((1 / ξ) * (1 / R) * √(3 / 4)) (1.5 * ξ) YMEP.Crystal.phiZak sec N

theorem mem_deltaAt {ξ R sec : ℝ} {ξB secB : Ball} (hξ : Mem ξ ξB) (hs : Mem sec secB) (N : ℕ)
    (h200 : 200 ≤ R) (h210 : R ≤ 210) (hfix : R = 207 / (1 + deltaE ξ R))
    (h1 : ξB.r < |ξB.c|) (h2 : (RalphaB ξB).r < |(RalphaB ξB).c|)
    (h3 : (smul 20 ξB).r < |(smul 20 ξB).c|) :
    Mem (deltaAt ξ R sec N) (deltaFreeB ξB phiBall (AFgB ξB (RalphaB ξB)) secB N) := by
  have hA := mem_AFg hξ (mem_Ralpha hξ h200 h210 hfix) h1 h2
  have h4 : piB.r < |piB.c| := by decide +kernel
  exact mem_deltaSlip hξ mem_phi hA hs N h3 h4

/-- strange: `ξ = α(1 − απ)` reproduces `+0.147799`. -/
theorem strange_c_pi {R : ℝ} (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) R)) :
    |deltaAt (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) R 0 183 - ((147799 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem (mem_deltaAt mem_xiPi mem_zero 183 h200 h210 hfix
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- bottom: `ξ = α` reproduces `+0.291949`. -/
theorem bottom_c_zero {R : ℝ} (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE YMEP.AlphaParams.alpha R)) :
    |deltaAt YMEP.AlphaParams.alpha R 0 8195 - ((291949 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem (mem_deltaAt mem_xiAlpha mem_zero 8195 h200 h210 hfix
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- W: `ξ = α`, boson sector, reproduces `+0.080615`. -/
theorem W_c_zero {R : ℝ} (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE YMEP.AlphaParams.alpha R)) :
    |deltaAt YMEP.AlphaParams.alpha R (YMEP.StrandEq.sectorOf .boson) 157455 - ((80615 / 1000000 : ℚ) : ℝ)|
      ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem (mem_deltaAt mem_xiAlpha mem_secBoson 157455 h200 h210 hfix
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end YMEP.HandTyped
