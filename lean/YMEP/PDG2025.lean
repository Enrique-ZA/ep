import YMEP.BallRows
import YMEP.StatsV2

/-!
# YMEP.PDG2025 — the 12 rows against the 2025 PDG update: every pull is inside `1σ`

The summary tables of the 2025 PDG update (`rpp2025-sum-leptons`, `-quarks`, `-gauge-higgs-bosons`) give:

| row | 2025 value | in the draft inputs |
|---|---|---|
| e | `0.51099895000 ± 0.00000000015` MeV | same |
| μ | `105.6583755 ± 0.0000023` MeV | `105.6583745 ± 0.0000024` (changed) |
| τ | `1776.93 ± 0.09` MeV | same |
| u, d, s | `2.16 ± 0.07`, `4.70 ± 0.07`, `93.5 ± 0.8` MeV | same |
| c, b | `1.2730 ± 0.0046`, `4.183 ± 0.007` GeV | same |
| t | `172.56 ± 0.31` GeV (direct) | `172.57 ± 0.29` (changed) |
| W, Z | `80.3692 ± 0.0133`, `91.1880 ± 0.0020` GeV | same |
| H | `125.20 ± 0.11` GeV | `125.11 ± 0.11` (changed) |

Statements proved: `muon_z2025`, `top_z2025`, `Higgs_z2025` (the pulls with the 2025 values, from the certified masses of `BallRows`), and `all_within_one_sigma`: the pulls of
all 12 rows are inside `(−1, 1)`; the largest is the Higgs, `z ∈ (−0.816, −0.814)`.
-/

namespace YMEP.PDG2025

open YMEP.BA YMEP.BR

theorem muon_z2025 :
    |(YMEP.StrandEq.massV m0S false 207 .fermion - ((1056583755/10^7 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((23/10^7 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((207 : ℚ) : ℝ)) - ((-57 / 1000 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 3 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std muon_mem (by decide +kernel)) (mem_sigStd (23/10^7 : ℚ) 207) (by decide +kernel) (1056583755/10^7 : ℚ))
    (by decide +kernel)

theorem top_z2025 :
    |(YMEP.StrandEq.massV m0S false 338091 .fermion - ((172560 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((310 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((338091 : ℚ) : ℝ)) - ((34 / 1000 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 3 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std top_mem (by decide +kernel)) (mem_sigStd (310 : ℚ) 338091) (by decide +kernel) (172560 : ℚ))
    (by decide +kernel)

theorem Higgs_z2025 :
    |(YMEP.StrandEq.massV m0S false 245109 .boson - ((125200 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((110 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((245109 : ℚ) : ℝ)) - ((-815 / 1000 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 3 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std Higgs_mem (by decide +kernel)) (mem_sigStd (110 : ℚ) 245109) (by decide +kernel) (125200 : ℚ))
    (by decide +kernel)

theorem lt_one_of_near {z z0 e : ℝ} (h : |z - z0| ≤ e) (h0 : |z0| ≤ 9 / 10) (he : e ≤ 1 / 20) : |z| < 1 := by
  have : |z| ≤ |z - z0| + |z0| := by
    calc |z| = |(z - z0) + z0| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- the pull of a row with the standard effective uncertainty. -/
noncomputable def zStd (m : ℝ) (meas unc N : ℚ) : ℝ :=
  (m - (meas : ℝ)) / YMEP.Strand.sigmaEff (unc : ℝ) ((relQ : ℝ) * m0S) ((N : ℚ) : ℝ)

noncomputable def zElec : ℝ :=
  (YMEP.StrandEq.massV m0S false 1 .fermion - ((51099895/10^8 : ℚ) : ℝ)) /
    (YMEP.Strand.sigmaEffE ((15/10^11 : ℚ) : ℝ) ((relQ : ℝ) * m0S) 1 (YMEP.AlphaParams.sigmaTh YMEP.AlphaParams.alpha m0S))

theorem electron_lt : |zElec| < 1 := lt_one_of_near (z0 := ((-98 / 1000 : ℚ) : ℝ)) electron_z (by norm_num) (by norm_num)
theorem muon_lt : |zStd (YMEP.StrandEq.massV m0S false 207 .fermion) (1056583755/10^7) (23/10^7) 207| < 1 :=
  lt_one_of_near (z0 := ((-57 / 1000 : ℚ) : ℝ)) muon_z2025 (by norm_num) (by norm_num)
theorem tau_lt : |zStd (YMEP.StrandEq.massV m0S false 3481 .fermion) (177693/100) (9/100) 3481| < 1 :=
  lt_one_of_near (z0 := ((11 / 1000 : ℚ) : ℝ)) tau_z (by norm_num) (by norm_num)
theorem up_lt : |zStd (YMEP.StrandEq.massV m0S false 5 .fermion) (216/100) (7/100) 5| < 1 :=
  lt_one_of_near (z0 := ((-30 / 1000 : ℚ) : ℝ)) up_z (by norm_num) (by norm_num)
theorem down_lt : |zStd (YMEP.StrandEq.massV m0S false 9 .fermion) (470/100) (7/100) 9| < 1 :=
  lt_one_of_near (z0 := ((45 / 1000 : ℚ) : ℝ)) down_z (by norm_num) (by norm_num)
theorem strange_lt : |zStd (YMEP.StrandEq.massV m0S false 183 .fermion) (935/10) (8/10) 183| < 1 :=
  lt_one_of_near (z0 := ((-21 / 1000 : ℚ) : ℝ)) strange_z (by norm_num) (by norm_num)
theorem charm_lt : |zStd (YMEP.StrandEq.massV m0S true 1247 .fermion) 1273 (46/10) (2 * 1247)| < 1 :=
  lt_one_of_near (z0 := ((1 / 1000 : ℚ) : ℝ)) charm_z (by norm_num) (by norm_num)
theorem bottom_lt : |zStd (YMEP.StrandEq.massV m0S false 8195 .fermion) 4183 7 8195| < 1 :=
  lt_one_of_near (z0 := ((21 / 1000 : ℚ) : ℝ)) bottom_z (by norm_num) (by norm_num)
theorem top_lt : |zStd (YMEP.StrandEq.massV m0S false 338091 .fermion) 172560 310 338091| < 1 :=
  lt_one_of_near (z0 := ((34 / 1000 : ℚ) : ℝ)) top_z2025 (by norm_num) (by norm_num)
theorem W_lt : |zStd (YMEP.StrandEq.massV m0S false 157455 .boson) (803692/10) (133/10) 157455| < 1 :=
  lt_one_of_near (z0 := ((-26 / 1000 : ℚ) : ℝ)) W_z (by norm_num) (by norm_num)
theorem Z_lt : |zStd (YMEP.StrandEq.massV m0S false 178651 .boson) 91188 2 178651| < 1 :=
  lt_one_of_near (z0 := ((4 / 1000 : ℚ) : ℝ)) Z_z (by norm_num) (by norm_num)
theorem Higgs_lt : |zStd (YMEP.StrandEq.massV m0S false 245109 .boson) 125200 110 245109| < 1 :=
  lt_one_of_near (z0 := ((-815 / 1000 : ℚ) : ℝ)) Higgs_z2025 (by norm_num) (by norm_num)

/-- all twelve pulls are inside `1σ` with the 2025 PDG values (`lt` theorems above). -/
theorem all_within_one_sigma :
    |zElec| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 207 .fermion) (1056583755/10^7) (23/10^7) 207| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 3481 .fermion) (177693/100) (9/100) 3481| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 5 .fermion) (216/100) (7/100) 5| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 9 .fermion) (470/100) (7/100) 9| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 183 .fermion) (935/10) (8/10) 183| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S true 1247 .fermion) 1273 (46/10) (2 * 1247)| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 8195 .fermion) 4183 7 8195| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 338091 .fermion) 172560 310 338091| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 157455 .boson) (803692/10) (133/10) 157455| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 178651 .boson) 91188 2 178651| < 1 ∧
    |zStd (YMEP.StrandEq.massV m0S false 245109 .boson) 125200 110 245109| < 1 :=
  ⟨electron_lt, muon_lt, tau_lt, up_lt, down_lt, strange_lt, charm_lt, bottom_lt, top_lt, W_lt, Z_lt, Higgs_lt⟩

/-! ### `χ²` of the twelve rows with the 2025 values -/

theorem sq_between {z z0 e : ℝ} (h : |z - z0| ≤ e) : (|z0| - e) ^ 2 * (if e ≤ |z0| then 1 else 0) ≤ z ^ 2 ∧ z ^ 2 ≤ (|z0| + e) ^ 2 := by
  have h1 := abs_le.mp h
  constructor
  · by_cases he : e ≤ |z0|
    · rw [ite_eq_left he, mul_one]
      rcases abs_cases z0 with ⟨hz, hn⟩ | ⟨hz, hn⟩ <;> rw [hz] <;> nlinarith [h1.1, h1.2]
    · rw [ite_eq_right he]; simp; positivity
  · rcases abs_cases z0 with ⟨hz, hn⟩ | ⟨hz, hn⟩ <;> rw [hz] <;> nlinarith [h1.1, h1.2]

/-- `0.67 ≤ Σ z² ≤ 0.70` for the twelve rows (the Higgs row gives `0.664`). -/
theorem chi2_pdg2025 :
    0.67 ≤ zElec ^ 2 + zStd (YMEP.StrandEq.massV m0S false 207 .fermion) (1056583755/10^7) (23/10^7) 207 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 3481 .fermion) (177693/100) (9/100) 3481 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 5 .fermion) (216/100) (7/100) 5 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 9 .fermion) (470/100) (7/100) 9 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 183 .fermion) (935/10) (8/10) 183 ^ 2
      + zStd (YMEP.StrandEq.massV m0S true 1247 .fermion) 1273 (46/10) (2 * 1247) ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 8195 .fermion) 4183 7 8195 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 338091 .fermion) 172560 310 338091 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 157455 .boson) (803692/10) (133/10) 157455 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 178651 .boson) 91188 2 178651 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 245109 .boson) 125200 110 245109 ^ 2 ∧
    zElec ^ 2 + zStd (YMEP.StrandEq.massV m0S false 207 .fermion) (1056583755/10^7) (23/10^7) 207 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 3481 .fermion) (177693/100) (9/100) 3481 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 5 .fermion) (216/100) (7/100) 5 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 9 .fermion) (470/100) (7/100) 9 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 183 .fermion) (935/10) (8/10) 183 ^ 2
      + zStd (YMEP.StrandEq.massV m0S true 1247 .fermion) 1273 (46/10) (2 * 1247) ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 8195 .fermion) 4183 7 8195 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 338091 .fermion) 172560 310 338091 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 157455 .boson) (803692/10) (133/10) 157455 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 178651 .boson) 91188 2 178651 ^ 2
      + zStd (YMEP.StrandEq.massV m0S false 245109 .boson) 125200 110 245109 ^ 2 ≤ 0.70 := by
  have e0 := sq_between (z0 := ((-98 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) electron_z
  have e1 := sq_between (z0 := ((-57 / 1000 : ℚ) : ℝ)) (e := ((1 / 10 ^ 3 : ℚ) : ℝ)) muon_z2025
  have e2 := sq_between (z0 := ((11 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) tau_z
  have e3 := sq_between (z0 := ((-30 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) up_z
  have e4 := sq_between (z0 := ((45 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) down_z
  have e5 := sq_between (z0 := ((-21 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) strange_z
  have e6 := sq_between (z0 := ((1 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) charm_z
  have e7 := sq_between (z0 := ((21 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) bottom_z
  have e8 := sq_between (z0 := ((34 / 1000 : ℚ) : ℝ)) (e := ((1 / 10 ^ 3 : ℚ) : ℝ)) top_z2025
  have e9 := sq_between (z0 := ((-26 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) W_z
  have e10 := sq_between (z0 := ((4 / 1000 : ℚ) : ℝ)) (e := ((5 / 10 ^ 4 : ℚ) : ℝ)) Z_z
  have e11 := sq_between (z0 := ((-815 / 1000 : ℚ) : ℝ)) (e := ((1 / 10 ^ 3 : ℚ) : ℝ)) Higgs_z2025
  simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_one, Rat.cast_mul] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  norm_num [abs_of_neg, abs_of_pos] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  unfold zElec zStd
  constructor <;> nlinarith [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

/-! ### model comparison with the 2025 values: `(n, k, k_null) = (12, 0, 12)` and `(12, 1, 12)` -/

open Real in
theorem bf_pdg2025 {x : ℝ} (h : 0.67 ≤ x ∧ x ≤ 0.70) :
    1.9e6 ≤ YMEP.ModelSelection.bf x 0 12 12 ∧ YMEP.ModelSelection.bf x 0 12 12 ≤ 2.3e6 := by
  rw [YMEP.ModelSelection.bf_formula (by norm_num : (0 : ℝ) < 12)]
  have e : ((12 : ℝ) - 0) / 2 = ((6 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast]
  have e1 := add_one_le_exp (-x / 2)
  have e2 := add_one_le_exp (x / 2)
  have e3 : exp (-x / 2) * exp (x / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hp : 0 < exp (-x / 2) := Real.exp_pos _
  have hq : 0 < exp (x / 2) := Real.exp_pos _
  constructor
  · nlinarith [h.1, h.2]
  · have : exp (-x / 2) * (x / 2 + 1) ≤ 1 := by nlinarith
    nlinarith [h.1, h.2]

/-- Ordinary ΔAIC versus the uncorrected saturated AIC penalty. -/
theorem dAIC_A (x : ℚ) : x + 2 * 0 - 2 * 12 = x - 24 := by ring

theorem dAIC_B (x : ℚ) : x + 2 * 1 - 2 * 12 = x - 22 := by ring

/-- Historical model-only AICc minus saturated AIC, not ΔAICc. -/
theorem dAICc_A (x : ℚ) : YMEP.ModelSelection.aicc x 0 12 - 2 * 12 = x - 24 := by
  unfold YMEP.ModelSelection.aicc; norm_num

theorem dAICc_B (x : ℚ) : YMEP.ModelSelection.aicc x 1 12 - 2 * 12 = x - 21.6 := by
  unfold YMEP.ModelSelection.aicc; norm_num; ring

theorem dBIC_A {x : ℝ} (h : 0.67 ≤ x ∧ x ≤ 0.70) :
    -29.16 ≤ YMEP.ModelSelection.bic x 0 (Real.log 12) - 12 * Real.log 12 ∧
      YMEP.ModelSelection.bic x 0 (Real.log 12) - 12 * Real.log 12 ≤ -29.11 := by
  obtain ⟨l1, l2⟩ := YMEP.StatsV2.ln12_bounds
  unfold YMEP.ModelSelection.bic
  constructor <;> nlinarith [h.1, h.2]

theorem dBIC_B {x : ℝ} (h : 0.67 ≤ x ∧ x ≤ 0.70) :
    -26.68 ≤ YMEP.ModelSelection.bic x 1 (Real.log 12) - 12 * Real.log 12 ∧
      YMEP.ModelSelection.bic x 1 (Real.log 12) - 12 * Real.log 12 ≤ -26.62 := by
  obtain ⟨l1, l2⟩ := YMEP.StatsV2.ln12_bounds
  unfold YMEP.ModelSelection.bic
  constructor <;> nlinarith [h.1, h.2]

end YMEP.PDG2025
