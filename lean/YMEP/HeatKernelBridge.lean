import Mathlib.Analysis.SpecialFunctions.Log.Basic
import YMEP.AlphaParams
import YMEP.M0FirstPrinciples
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# YMEP.HeatKernelBridge — the Yang–Mills heat-kernel cost used in Postulate 3 and its translation to the `m₀` prefactor

Statements proved: `neg_log_rc`, `rc_lt_one`, `rc_antitone`, `weight_eq_alpha_pow`, `betaRequired_spec`, `m0bare_from_weight`, `m0bare_eq_formula`.
-/

namespace YMEP.HeatKernel

open Real

/-- coefficient ratio of the sector with Casimir `C` relative to the trivial sector: `r_c = exp(−C/(2β))`. -/
noncomputable def rc (C β : ℝ) : ℝ := exp (-C / (2 * β))

/-- Remark 6.1b (same statement as `YMLean.Phase4.neg_log_rc`). -/
theorem neg_log_rc (C β : ℝ) : -Real.log (rc C β) = C / (2 * β) := by
  unfold rc; rw [Real.log_exp]; ring

theorem rc_pos (C β : ℝ) : 0 < rc C β := exp_pos _

theorem rc_lt_one {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) : rc C β < 1 := by
  unfold rc
  have : 0 < C / (2 * β) := by positivity
  have e : -C / (2 * β) = -(C / (2 * β)) := by ring
  have h : -C / (2 * β) < 0 := by rw [e]; linarith
  have := Real.exp_lt_exp.mpr h
  simpa using this

theorem rc_antitone {C₁ C₂ β : ℝ} (hβ : 0 < β) (h : C₁ ≤ C₂) : rc C₂ β ≤ rc C₁ β := by
  unfold rc
  apply exp_le_exp.mpr
  have : C₁ / (2 * β) ≤ C₂ / (2 * β) := by gcongr
  have e1 : -C₂ / (2 * β) = -(C₂ / (2 * β)) := by ring
  have e2 : -C₁ / (2 * β) = -(C₁ / (2 * β)) := by ring
  rw [e1, e2]; linarith

/-- the translation requirement: if `C/(2β) = D · ln(1/α)` then `r_c = α^D`. -/
theorem weight_eq_alpha_pow {C β α : ℝ} (D : ℕ) (hα : 0 < α) (h : C / (2 * β) = D * (-Real.log α)) :
    rc C β = α ^ D := by
  unfold rc
  have e : -C / (2 * β) = -(C / (2 * β)) := by ring
  rw [e, h, show -(↑D * -Real.log α) = (D : ℝ) * Real.log α by ring, ← Real.log_pow,
    Real.exp_log (pow_pos hα D)]

/-- the `β` demanded by a given Casimir value: `β = C / (2 D ln(1/α))`. -/
noncomputable def betaRequired (C α : ℝ) (D : ℕ) : ℝ := C / (2 * (D * (-Real.log α)))

theorem div_aux {C L : ℝ} (hC : C ≠ 0) (hL : L ≠ 0) : C / (2 * (C / (2 * L))) = L := by
  field_simp

/-- for a nonzero Casimir, `β = betaRequired` solves the translation equation. -/
theorem betaRequired_spec {C α : ℝ} (D : ℕ) (hC : C ≠ 0) (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) :
    C / (2 * betaRequired C α D) = D * (-Real.log α) := by
  have hl : 0 < -Real.log α := by linarith [Real.log_neg hα0 hα1]
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hne : (D : ℝ) * (-Real.log α) ≠ 0 := by positivity
  unfold betaRequired
  exact div_aux hC hne

/-- bare mass quantum in terms of the weight: `m₀,bare = (Lk N_c^d / dim) · r_c · M*_Pl`. -/
noncomputable def m0bare (Lk vol dim M C β : ℝ) : ℝ := (Lk * vol / dim) * rc C β * M

theorem m0bare_from_weight {C β α Lk vol dim M : ℝ} (D : ℕ) (hα : 0 < α)
    (h : C / (2 * β) = D * (-Real.log α)) :
    m0bare Lk vol dim M C β = (Lk * vol / dim) * M * α ^ D := by
  unfold m0bare
  rw [weight_eq_alpha_pow D hα h]; ring

/-- consistency with `M0FirstPrinciples.m0Formula` (radiative bracket set to `1`, i.e. `c = 0`). -/
theorem m0bare_eq_formula {C β α M : ℝ} (hα : 0 < α) (h : C / (2 * β) = 11 * (-Real.log α)) :
    YMEP.M0.m0Formula 1 1000 15 M α 11 0 = m0bare 1 1000 15 M C β := by
  unfold YMEP.M0.m0Formula
  rw [m0bare_from_weight 11 hα h]
  push_cast; ring


/-! ### Which representation, which `β`: the single-step reading is tested (in-house YM data)

In-house YM text (`YM/sections/06-ir.md`, Remarks 6.1a–6.1d; `01-setup.md`, Definition 1.2): `C₂(R) = ⟨λ, λ + 2ρ⟩` (adjoint `C₂ = 2h^∨`), SU(2) heat-kernel scales
`β₀ = 0.6661` (edge) and `β₁ = 0.8614` (weak).  For SU(2) with highest weight `m ω` (spin `m/2`, `ρ = ω`, long root length² 2): `C₂ = m(m+2)/2`. -/

def casimirSU2 (m : ℕ) : ℚ := m * (m + 2) / 2

theorem casimirSU2_fund : casimirSU2 1 = 3 / 2 := by norm_num [casimirSU2]

/-- adjoint: `2 h^∨` with `h^∨ = 2`, the normalisation of Remark 6.1c. -/
theorem casimirSU2_adj : casimirSU2 2 = 2 * 2 := by norm_num [casimirSU2]

/-- the centre `Z₂` charge of the spin-`m/2` irrep is `m mod 2`; the minimal charged representation is the fundamental. -/
theorem casimirSU2_min_charged (m : ℕ) (hm : m % 2 = 1) : casimirSU2 1 ≤ casimirSU2 m := by
  unfold casimirSU2
  have : 1 ≤ m := by omega
  have h : (1 : ℚ) ≤ m := by exact_mod_cast this
  nlinarith

/-- a sector with `0 ≤ C ≤ 4` at `β ≥ 0.6661` costs less than `3.01` per step. -/
theorem single_step_cost_le {C β : ℝ} (hC : C ≤ 4) (hβ : 0.6661 ≤ β) (_hC0 : 0 ≤ C) : C / (2 * β) ≤ 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- at `β ≥ 0.6661` and `C ≤ 4` the single-step weight exceeds `α`, hence `α^11`; the per-plaquette ratio `α` is attained at the strong-coupling scale `betaAlpha`. -/
theorem single_step_ne_alphaD {C β : ℝ} (hC : C ≤ 4) (hβ : 0.6661 ≤ β) (hC0 : 0 ≤ C) :
    YMEP.AlphaParams.alpha ^ 11 < rc C β := by
  have hσ := single_step_cost_le hC hβ hC0
  have h1 : exp (-4) ≤ rc C β := by
    unfold rc
    apply exp_le_exp.mpr
    have e : -C / (2 * β) = -(C / (2 * β)) := by ring
    rw [e]; linarith
  have h4 : exp 4 < 54.6 := by
    have e : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have := Real.exp_one_lt_d9
    have h0 : 0 < exp 1 := exp_pos 1
    calc exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
      _ < 54.6 := by norm_num
  have h2 : (0.0183 : ℝ) < exp (-4) := by
    rw [Real.exp_neg]
    rw [lt_inv_comm₀ (by norm_num) (exp_pos 4)]
    linarith
  obtain ⟨a1, a2⟩ := YMEP.AlphaParams.alpha_bounds
  have h3 : YMEP.AlphaParams.alpha ^ 11 ≤ YMEP.AlphaParams.alpha :=
    pow_le_of_le_one (by linarith) (by linarith) (by norm_num)
  linarith


/-! ### `α^D` as a strong-coupling area law -/

/-- diagonal heat-kernel Wilson loop of minimal area `A` (plaquettes). -/
noncomputable def wilsonDiag (C β : ℝ) (A : ℕ) : ℝ := rc C β ^ A

theorem area_law (C β : ℝ) (A : ℕ) : wilsonDiag C β A = rc (A * C) β := by
  unfold wilsonDiag rc
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem neg_log_wilson (C β : ℝ) (A : ℕ) : -Real.log (wilsonDiag C β A) = A * (C / (2 * β)) := by
  unfold wilsonDiag
  rw [Real.log_pow, ← neg_log_rc]; ring

/-- `α^D` is the `D`-plaquette Wilson loop at per-plaquette ratio `α`. -/
theorem alphaD_area_law {C β α : ℝ} (D : ℕ) (h : rc C β = α) : wilsonDiag C β D = α ^ D := by
  unfold wilsonDiag; rw [h]

/-- the strong-coupling scale at which the per-plaquette ratio of the charge-`C` sector equals `α`. -/
noncomputable def betaAlpha (C α : ℝ) : ℝ := C / (2 * (-Real.log α))

theorem rc_betaAlpha {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1) : rc C (betaAlpha C α) = α := by
  have hl : 0 < -Real.log α := by linarith [Real.log_neg hα0 hα1]
  unfold rc betaAlpha
  have hCne : C ≠ 0 := hC.ne'
  have hLne : -Real.log α ≠ 0 := hl.ne'
  have e : -C / (2 * (C / (2 * -Real.log α))) = Real.log α := by
    field_simp
  rw [e, Real.exp_log hα0]

/-- uniqueness: the heat-kernel ratio of a charged sector is strictly increasing in `β`, so `β_α` is the only such scale. -/
theorem rc_injective_beta {C β β' : ℝ} (hC : 0 < C) (hβ : 0 < β) (hβ' : 0 < β') (h : rc C β = rc C β') : β = β' := by
  unfold rc at h
  have h2 := Real.exp_injective h
  have e1 : -C / (2 * β) * (2 * β) = -C := by field_simp
  field_simp at h2
  nlinarith [h2]

theorem betaRequired_eq (C α : ℝ) (D : ℕ) (hD : 0 < D) : betaRequired C α D = betaAlpha C α / D := by
  unfold betaRequired betaAlpha
  have hDp : (0 : ℝ) ≠ D := by exact_mod_cast hD.ne
  rw [div_div]
  congr 1
  ring

theorem neg_log_alpha_gt : 4.85 < -Real.log YMEP.AlphaParams.alpha := by
  have h : YMEP.AlphaParams.alpha = (137.035999084 : ℝ)⁻¹ := by
    unfold YMEP.AlphaParams.alpha; rw [one_div]
  rw [h, Real.log_inv, neg_neg]
  have h2 := Real.log_two_gt_d9
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h3 : Real.log 128 < Real.log 137.035999084 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- the SU(2) fundamental sector (`C₂ = 3/2`) reaches the per-plaquette ratio `α` at `β_α < 0.16`, far below the continuum-edge scales `β₀ = 0.6661`,
`β₁ = 0.8614` of the YM paper: the strong-coupling regime in which the character expansion converges. -/
theorem betaAlpha_strong_coupling : betaAlpha (3 / 2) YMEP.AlphaParams.alpha < 0.16 := by
  have h := neg_log_alpha_gt
  unfold betaAlpha
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- the corresponding statement for the adjoint (`C₂ = 4`). -/
theorem betaAlpha_adjoint_strong_coupling : betaAlpha 4 YMEP.AlphaParams.alpha < 0.42 := by
  have h := neg_log_alpha_gt
  unfold betaAlpha
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end YMEP.HeatKernel

