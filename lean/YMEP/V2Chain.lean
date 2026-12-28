import YMEP.HeatKernelBridge
import YMEP.BirefringenceV2
import YMEP.MeshIntegers
import YMEP.RadiativeBridge
import YMEP.M0Numerics

/-!
# YMEP.V2Chain — the v2 derivation chain, closed modulo exactly the physical identifications that Lean cannot supply
-/

namespace YMEP.V2Chain

open Real YMEP.BirefV2 YMEP.HeatKernel

/-- the residual physical identifications. -/
structure Hyps where
  C : ℝ
  β : ℝ
  c : ℝ
  Δθ : ℝ
  hC : 0 < C
  hβ : 0 < β
  heat : C / (2 * β) = 11 * (-Real.log YMEP.AlphaParams.alpha)
  anomaly : c = (YMEP.MeshInt.meshReadouts.linking : ℝ)
  winding : Δθ = 2 * π * 1

/-- the draft's `m₀` equals the heat-kernel bare cost times the radiative bracket; its value is certified; and `β = α/2` rad. -/
theorem chain (H : Hyps) :
    YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) =
      m0bare 1 1000 15 YMEP.V2Constants.mPlStarMeV H.C H.β *
        (1 + YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 * (1 + YMEP.AlphaParams.alpha * (1 - 11))) ∧
    (0.510425 < YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) ∧
      YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) < 0.510429) ∧
    betaAxion H.c H.Δθ = YMEP.AlphaParams.alpha / 2 := by
  have hα : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
  refine ⟨?_, YMEP.M0Num.m0_bounds_constants, ?_⟩
  · rw [m0bare_from_weight 11 hα H.heat]
    unfold YMEP.M0.m0Formula
    push_cast; ring
  · rw [H.anomaly, H.winding]
    exact beta_from_primitive_winding

/-- the hypotheses are consistent: for `C = 3/2` (SU(2) fundamental) the required scale is `β = betaRequired`; and `Hyps` is inhabited by that choice. -/
noncomputable def hypsOfFundamental : Hyps where
  C := 3 / 2
  β := betaRequired (3 / 2) YMEP.AlphaParams.alpha 11
  c := (YMEP.MeshInt.meshReadouts.linking : ℝ)
  Δθ := 2 * π * 1
  hC := by norm_num
  hβ := by
    unfold betaRequired
    have hα0 : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
    have hα1 : YMEP.AlphaParams.alpha < 1 := by linarith [YMEP.AlphaParams.alpha_bounds.2]
    have hl : 0 < -Real.log YMEP.AlphaParams.alpha := by linarith [Real.log_neg hα0 hα1]
    positivity
  heat := by
    have hα0 : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
    have hα1 : YMEP.AlphaParams.alpha < 1 := by linarith [YMEP.AlphaParams.alpha_bounds.2]
    exact betaRequired_spec 11 (by norm_num) (by norm_num) hα0 hα1
  anomaly := rfl
  winding := rfl

/-- the scale demanded for the SU(2) fundamental is far below the YM paper's `β ≥ 0.6661`: the hypothesis `heat` is *not* the single-step YM value
(`HeatKernel.single_step_ne_alphaD`); it asserts a different scale or a composite of steps. -/
theorem heat_needs_other_scale :
    ¬ (0.6661 ≤ hypsOfFundamental.β) := by
  intro h
  have h1 := single_step_ne_alphaD (C := hypsOfFundamental.C) (β := hypsOfFundamental.β) (by norm_num [hypsOfFundamental]) h
    (by norm_num [hypsOfFundamental])
  have h2 : rc hypsOfFundamental.C hypsOfFundamental.β = YMEP.AlphaParams.alpha ^ 11 := by
    have hα0 : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
    exact weight_eq_alpha_pow 11 hα0 hypsOfFundamental.heat
  linarith


/-! ### The area-law form of the heat-kernel

The single field-equation `C/(2β) = D ln(1/α)` is replaced by the structural statement "the per-plaquette character ratio of the charged sector equals `α`", with `D`
plaquettes of area; `α^D` is then the Wilson loop (`HeatKernel.alphaD_area_law`).  The instance below sits at `β_α < 0.16`, inside the strong-coupling region. -/

structure HypsArea where
  C : ℝ
  β : ℝ
  hC : 0 < C
  hβ : 0 < β
  ratio : rc C β = YMEP.AlphaParams.alpha

theorem chain_area (H : HypsArea) :
    wilsonDiag H.C H.β 11 = YMEP.AlphaParams.alpha ^ 11 ∧
    YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) =
      (1000 / 15 : ℝ) * YMEP.V2Constants.mPlStarMeV * wilsonDiag H.C H.β 11 *
        (1 + YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 * (1 + YMEP.AlphaParams.alpha * (1 - 11))) := by
  refine ⟨alphaD_area_law 11 H.ratio, ?_⟩
  rw [alphaD_area_law 11 H.ratio]
  unfold YMEP.M0.m0Formula
  push_cast; ring

noncomputable def hypsAreaFundamental : HypsArea where
  C := 3 / 2
  β := betaAlpha (3 / 2) YMEP.AlphaParams.alpha
  hC := by norm_num
  hβ := by
    have h := neg_log_alpha_gt
    unfold betaAlpha
    positivity
  ratio := by
    have hα0 : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
    have hα1 : YMEP.AlphaParams.alpha < 1 := by linarith [YMEP.AlphaParams.alpha_bounds.2]
    exact rc_betaAlpha (by norm_num) hα0 hα1

/-- the instance is at strong coupling: its scale is below every YM continuum-edge scale. -/
theorem hypsAreaFundamental_strong : hypsAreaFundamental.β < 0.16 := betaAlpha_strong_coupling

end YMEP.V2Chain

