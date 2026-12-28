import YMEP.BreitWigner
import YMEP.BirefringenceV2
import YMEP.HeatKernelBridge
import YMEP.BallRows
import YMEP.Identification
import YMEP.M0Numerics

/-!
# YMEP.ResidualDerivations — what can be derived about the four residual items

Statements proved: `transmission_le_one`, `transmission_eq_one_iff`, `perfect_vertexStrength` (D10); `windingEnergy_ge`, `windingEnergy_eq_iff`, `lowest_sector_beta` (§9.2);
`u1_ratio_EM_gt`, `effective_coupling_gt` (D7); `two_loop_standard_shift` (D8: replacing the draft's `+α` by the standard `3α/(4π)` moves the muon row by more than `3σ_eff`
of the model's own anchor).  The last is the shift of the muon row under that replacement.
-/

namespace YMEP.Resid

open Real

/-! ### D10: "ideal coupling" is the unique maximum of transmission -/

/-- transmission of a channel with coupling parameter `x`: `T = 4x/(1+x)²` (`x = 1`: perfect coupling, `r = 0`). -/
noncomputable def transmission (x : ℝ) : ℝ := 4 * x / (1 + x) ^ 2

theorem transmission_le_one {x : ℝ} (hx : 0 ≤ x) : transmission x ≤ 1 := by
  unfold transmission
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (x - 1)]

theorem transmission_eq_one_iff {x : ℝ} (hx : 0 ≤ x) : transmission x = 1 ↔ x = 1 := by
  unfold transmission
  rw [div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    have : (x - 1) ^ 2 = 0 := by nlinarith
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
  · intro h; rw [h]; norm_num

/-- if every independent vertex parameter is perfectly coupled (maximal transmission), the vertex strength is the number of parameters, `10 = N_c`. -/
theorem perfect_vertexStrength (x : YMEP.BW.VertexParam → ℝ) (hx : ∀ c, 0 ≤ x c)
    (h : ∀ c, transmission (x c) = 1) : ∑ c, x c = 10 := by
  have h1 : ∀ c, x c = 1 := fun c => (transmission_eq_one_iff (hx c)).mp (h c)
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have := YMEP.BW.card_vertexParam
  rw [this]; norm_num

/-! ### §9.2: the lowest-energy non-zero winding sector rotates by `α/2` -/

/-- winding energy of a rotor of stiffness `ρ` on a ring of length `L`: `E_n = (ρ/2)(2πn)²/L`. -/
noncomputable def windingEnergy (ρ L : ℝ) (n : ℤ) : ℝ := ρ / 2 * (2 * π * n) ^ 2 / L

theorem windingEnergy_ge {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) {n : ℤ} (hn : n ≠ 0) :
    windingEnergy ρ L 1 ≤ windingEnergy ρ L n := by
  unfold windingEnergy
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_pos_of_ne_zero hn, Int.one_le_abs hn, sq_abs n]
    exact_mod_cast this
  have hp := Real.pi_pos
  push_cast
  apply div_le_div_of_nonneg_right _ hL.le
  have : (2 * π * 1) ^ 2 ≤ (2 * π * n) ^ 2 := by nlinarith [sq_nonneg π]
  nlinarith [mul_pos hρ hp]

theorem sq_eq_one_iff_of_ne_zero'' {n : ℤ} (h : n ^ 2 = 1) : n = 1 ∨ n = -1 := by
  have : (n - 1) * (n + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; omega
  · right; omega

theorem windingEnergy_eq_iff {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) {n : ℤ} (_hn : n ≠ 0) :
    windingEnergy ρ L n = windingEnergy ρ L 1 ↔ n = 1 ∨ n = -1 := by
  unfold windingEnergy
  have hp := Real.pi_pos
  constructor
  · intro h
    have h2 : (n : ℝ) ^ 2 = 1 := by
      have hL' : L ≠ 0 := hL.ne'
      field_simp at h
      push_cast at h
      nlinarith [mul_pos hρ hp, sq_nonneg π]
    have h3 : n ^ 2 = 1 := by exact_mod_cast h2
    exact sq_eq_one_iff_of_ne_zero'' h3
  · rintro (h | h) <;> simp [h]

/-- the lowest-energy non-zero winding sector (`n = ±1`) with `c = 1` rotates the polarization by `α/2` in magnitude. -/
theorem lowest_sector_beta {n : ℤ} (h : n = 1 ∨ n = -1) :
    |YMEP.BirefV2.betaAxion ((1 : ℤ) : ℝ) (2 * π * n)| = YMEP.AlphaParams.alpha / 2 := by
  have e := YMEP.BirefV2.beta_integer_multiple 1 n
  have hα : 0 < YMEP.AlphaParams.alpha := by linarith [YMEP.AlphaParams.alpha_bounds.1]
  rw [e]
  have hh : 0 < YMEP.AlphaParams.alpha / 2 := by positivity
  rcases h with rfl | rfl
  · simpa using abs_of_pos hh
  · have : |(((1 * -1 : ℤ) : ℝ)) * (YMEP.AlphaParams.alpha / 2)| = YMEP.AlphaParams.alpha / 2 := by
      simp [abs_of_pos hh]
    exact this

/-! ### D7: the EM `U(1)` per-plaquette ratio is not `α` -/

/-- Villain/heat-kernel charge-1 coefficient of `U(1)` at coupling `e²` (`β = 1/e²`): `rc 1 β = exp(−e²/2)`. -/
theorem u1_ratio_EM (e2 : ℝ) (he : 0 < e2) : YMEP.HeatKernel.rc 1 (1 / e2) = exp (-(e2 / 2)) := by
  unfold YMEP.HeatKernel.rc
  congr 1
  field_simp

/-- at the electromagnetic coupling `e² = 4πα` the ratio is `exp(−2πα) > 0.95`, not `α`. -/
theorem u1_ratio_EM_gt : 0.95 < YMEP.HeatKernel.rc 1 (1 / (4 * π * YMEP.AlphaParams.alpha)) := by
  have hα := YMEP.AlphaParams.alpha_bounds
  have hπ := Real.pi_lt_d4
  have hp := Real.pi_pos
  have he : 0 < 4 * π * YMEP.AlphaParams.alpha := by nlinarith [hα.1]
  rw [u1_ratio_EM _ he]
  have := Real.add_one_le_exp (-(4 * π * YMEP.AlphaParams.alpha / 2))
  nlinarith [hα.1, hα.2]

/-- the coupling at which the charge-1 ratio equals `α` is `e²_eff = 2 ln(1/α) > 100 e²`. -/
theorem effective_coupling_gt : 100 * (4 * π * YMEP.AlphaParams.alpha) < 2 * (-Real.log YMEP.AlphaParams.alpha) := by
  have hα := YMEP.AlphaParams.alpha_bounds
  have hπ := Real.pi_lt_d4
  have hl := YMEP.HeatKernel.neg_log_alpha_gt
  nlinarith [hα.1, hα.2, Real.pi_pos]

/-! ### D8: the draft's `+α` against the standard two-loop coefficient `3α/(4π)`, tested on the model's own muon anchor -/

noncomputable def f0 : ℝ :=
  1 + YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 * (1 + YMEP.AlphaParams.alpha * (1 - 11))

noncomputable def f1 : ℝ :=
  1 + YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 *
    (1 + YMEP.AlphaParams.alpha * (1 - 11) - YMEP.AlphaParams.alpha + 3 * YMEP.AlphaParams.alpha / (4 * π))

theorem m0S_eq_bare_mul_f0 :
    YMEP.BR.m0S = (1000 / 15 : ℝ) * YMEP.V2Constants.mPlStarScriptMeV * YMEP.AlphaParams.alpha ^ 11 * f0 := by
  unfold YMEP.BR.m0S YMEP.M0.m0Formula f0
  push_cast; ring

theorem muon_mass_eq : YMEP.StrandEq.massV YMEP.BR.m0S false 207 .fermion = YMEP.BR.m0S * 207 := by
  simp [YMEP.StrandEq.massV, YMEP.StrandEq.delta_muon_zero]

theorem two_loop_standard_shift :
    ((207 : ℝ) * (YMEP.BR.m0S * f1 / f0) - 105.6583745) /
        YMEP.Strand.sigmaEff (24 / 10 ^ 7) ((YMEP.BR.relQ : ℝ) * YMEP.BR.m0S) 207 < -3 := by
  have hα := YMEP.AlphaParams.alpha_bounds
  have hc := YMEP.M0Num.cos2_bounds
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hm := YMEP.BR.muon_mass
  rw [muon_mass_eq] at hm
  rw [abs_le] at hm
  push_cast at hm
  have hX1 : 105.65825 ≤ YMEP.BR.m0S * 207 := by linarith [hm.1]
  have hX2 : YMEP.BR.m0S * 207 ≤ 105.65835 := by linarith [hm.2]
  have hm0 : 0 < YMEP.BR.m0S := by linarith
  -- f0 bounds
  have hf0pos : 0 < f0 := by
    unfold f0; nlinarith [mul_pos (by linarith : (0:ℝ) < YMEP.AlphaParams.alpha) (by linarith [hc.1] : (0:ℝ) < cos (π / 10) ^ 2)]
  have hf0le : f0 ≤ 1.0067 := by
    unfold f0
    nlinarith [mul_pos (by linarith : (0:ℝ) < YMEP.AlphaParams.alpha) (by linarith [hc.1] : (0:ℝ) < cos (π / 10) ^ 2),
      mul_le_mul hα.2.le hc.2.le (by linarith [hc.1]) (by linarith [hα.1])]
  -- f0 - f1 = a * c * (a - 3a/(4π))
  have hd : f0 - f1 = YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 *
      (YMEP.AlphaParams.alpha * (1 - 3 / (4 * π))) := by
    unfold f0 f1
    have : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have h34 : 3 / (4 * π) ≤ 0.2388 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hk : 0.7612 ≤ 1 - 3 / (4 * π) := by linarith
  have hY : 0.0072973 * 0.904508497 * (0.0072973 * 0.7612) ≤
      YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 * (YMEP.AlphaParams.alpha * (1 - 3 / (4 * π))) := by
    have hA : (0.0072973 : ℝ) ≤ YMEP.AlphaParams.alpha := hα.1.le
    have hC : (0.904508497 : ℝ) ≤ cos (π / 10) ^ 2 := hc.1.le
    have hB : (0.0072973 * 0.7612 : ℝ) ≤ YMEP.AlphaParams.alpha * (1 - 3 / (4 * π)) :=
      mul_le_mul hA hk (by norm_num) (by linarith)
    have hAC : (0.0072973 * 0.904508497 : ℝ) ≤ YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 :=
      mul_le_mul hA hC (by norm_num) (by linarith)
    exact mul_le_mul hAC hB (by norm_num) (by positivity)
  have hshift : 3.84e-3 ≤ (YMEP.BR.m0S * 207) * (f0 - f1) / f0 := by
    rw [hd, le_div_iff₀ hf0pos]
    have h1 : 105.65825 * (0.0072973 * 0.904508497 * (0.0072973 * 0.7612)) ≤
        (YMEP.BR.m0S * 207) * (YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 * (YMEP.AlphaParams.alpha * (1 - 3 / (4 * π)))) := by
      gcongr
    nlinarith [h1, hf0le, hf0pos]
  -- sigma upper bound
  have hrel : (YMEP.BR.relQ : ℝ) < 1.1238e-5 := by unfold YMEP.BR.relQ; norm_num
  have hrel0 : (0 : ℝ) ≤ YMEP.BR.relQ := by unfold YMEP.BR.relQ; norm_num
  have hσ : YMEP.Strand.sigmaEff (24 / 10 ^ 7) ((YMEP.BR.relQ : ℝ) * YMEP.BR.m0S) 207 ≤ 1.1901e-3 := by
    unfold YMEP.Strand.sigmaEff
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · have hs : (YMEP.BR.relQ : ℝ) * YMEP.BR.m0S * 207 ≤ 1.1238e-5 * 105.65835 := by
        have : (YMEP.BR.relQ : ℝ) * YMEP.BR.m0S * 207 = YMEP.BR.relQ * (YMEP.BR.m0S * 207) := by ring
        rw [this]
        exact mul_le_mul hrel.le hX2 (by positivity) (by norm_num)
      have hs0 : 0 ≤ (YMEP.BR.relQ : ℝ) * YMEP.BR.m0S * 207 := by positivity
      nlinarith [hs, hs0]
  have hσpos : 0 < YMEP.Strand.sigmaEff (24 / 10 ^ 7) ((YMEP.BR.relQ : ℝ) * YMEP.BR.m0S) 207 :=
    YMEP.Strand.sigmaEff_pos _ _ (by norm_num)
  rw [div_lt_iff₀ hσpos]
  -- numerator
  have hnum : (207 : ℝ) * (YMEP.BR.m0S * f1 / f0) =
      YMEP.BR.m0S * 207 - (YMEP.BR.m0S * 207) * (f0 - f1) / f0 := by
    field_simp
    ring
  rw [hnum]
  nlinarith [hshift, hσ, hX2]

noncomputable def f2 : ℝ :=
  1 + YMEP.AlphaParams.alpha * ((2 + √3) / 4) * (1 + YMEP.AlphaParams.alpha * (1 - 11))

theorem muon_sigma_le :
    YMEP.Strand.sigmaEff (24 / 10 ^ 7) ((YMEP.BR.relQ : ℝ) * YMEP.BR.m0S) 207 ≤ 1.1901e-3 := by
  have hm := YMEP.BR.muon_mass
  rw [muon_mass_eq] at hm
  rw [abs_le] at hm
  push_cast at hm
  have hX2 : YMEP.BR.m0S * 207 ≤ 105.65835 := by linarith [hm.2]
  have hrel : (YMEP.BR.relQ : ℝ) < 1.1238e-5 := by unfold YMEP.BR.relQ; norm_num
  have hrel0 : (0 : ℝ) ≤ YMEP.BR.relQ := by unfold YMEP.BR.relQ; norm_num
  have hm0 : 0 < YMEP.BR.m0S := by linarith [YMEP.Ident.m0S_bounds.1]
  unfold YMEP.Strand.sigmaEff
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · have hs : (YMEP.BR.relQ : ℝ) * YMEP.BR.m0S * 207 ≤ 1.1238e-5 * 105.65835 := by
      have : (YMEP.BR.relQ : ℝ) * YMEP.BR.m0S * 207 = YMEP.BR.relQ * (YMEP.BR.m0S * 207) := by ring
      rw [this]
      exact mul_le_mul hrel.le hX2 (by positivity) (by norm_num)
    have hs0 : 0 ≤ (YMEP.BR.relQ : ℝ) * YMEP.BR.m0S * 207 := by positivity
    nlinarith [hs, hs0]

/-- replacing `cos²(π/10)` by `cos²(π/12) = (2+√3)/4` in the bracket moves the muon row to `z > 10`. -/
theorem cos_pi12_shift :
    10 < ((207 : ℝ) * (YMEP.BR.m0S * f2 / f0) - 105.6583745) /
        YMEP.Strand.sigmaEff (24 / 10 ^ 7) ((YMEP.BR.relQ : ℝ) * YMEP.BR.m0S) 207 := by
  have hα := YMEP.AlphaParams.alpha_bounds
  have hc := YMEP.M0Num.cos2_bounds
  have hm := YMEP.BR.muon_mass
  rw [muon_mass_eq] at hm
  rw [abs_le] at hm
  push_cast at hm
  have hX1 : 105.65825 ≤ YMEP.BR.m0S * 207 := by linarith [hm.1]
  have hX2 : YMEP.BR.m0S * 207 ≤ 105.65835 := by linarith [hm.2]
  have hf0pos : 0 < f0 := by
    unfold f0; nlinarith [mul_pos (by linarith : (0:ℝ) < YMEP.AlphaParams.alpha) (by linarith [hc.1] : (0:ℝ) < cos (π / 10) ^ 2)]
  have hf0le : f0 ≤ 1.0067 := by
    unfold f0
    nlinarith [mul_pos (by linarith : (0:ℝ) < YMEP.AlphaParams.alpha) (by linarith [hc.1] : (0:ℝ) < cos (π / 10) ^ 2),
      mul_le_mul hα.2.le hc.2.le (by linarith [hc.1]) (by linarith [hα.1])]
  have s3 : (1.732 : ℝ) < √3 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have hcp : (0.933 : ℝ) ≤ (2 + √3) / 4 := by linarith
  have hdiff : f2 - f0 = YMEP.AlphaParams.alpha * (((2 + √3) / 4) - cos (π / 10) ^ 2) * (1 + YMEP.AlphaParams.alpha * (1 - 11)) := by
    unfold f2 f0; ring
  have hβ : (0.926 : ℝ) ≤ 1 + YMEP.AlphaParams.alpha * (1 - 11) := by nlinarith [hα.2]
  have hcd : (0.02849 : ℝ) ≤ ((2 + √3) / 4) - cos (π / 10) ^ 2 := by linarith [hc.2]
  have hpos : 0 ≤ ((2 + √3) / 4) - cos (π / 10) ^ 2 := by linarith
  have hprod : 0.0072973 * 0.02849 * 0.926 ≤ f2 - f0 := by
    rw [hdiff]
    have h1 : (0.0072973 * 0.02849 : ℝ) ≤ YMEP.AlphaParams.alpha * (((2 + √3) / 4) - cos (π / 10) ^ 2) :=
      mul_le_mul hα.1.le hcd (by norm_num) (by linarith [hα.1])
    exact mul_le_mul h1 hβ (by norm_num) (by positivity)
  have hshift : 0.0201 ≤ (YMEP.BR.m0S * 207) * (f2 - f0) / f0 := by
    rw [le_div_iff₀ hf0pos]
    have h1 : 105.65825 * (0.0072973 * 0.02849 * 0.926) ≤ (YMEP.BR.m0S * 207) * (f2 - f0) :=
      mul_le_mul hX1 hprod (by norm_num) (by positivity)
    nlinarith [h1, hf0le, hf0pos]
  have hσ := muon_sigma_le
  have hσpos : 0 < YMEP.Strand.sigmaEff (24 / 10 ^ 7) ((YMEP.BR.relQ : ℝ) * YMEP.BR.m0S) 207 :=
    YMEP.Strand.sigmaEff_pos _ _ (by norm_num)
  rw [lt_div_iff₀ hσpos]
  have hnum : (207 : ℝ) * (YMEP.BR.m0S * f2 / f0) =
      YMEP.BR.m0S * 207 + (YMEP.BR.m0S * 207) * (f2 - f0) / f0 := by
    field_simp
    ring
  rw [hnum]
  nlinarith [hshift, hσ, hX1]

end YMEP.Resid

