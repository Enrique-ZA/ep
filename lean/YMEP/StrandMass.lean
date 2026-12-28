import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# YMEP.StrandMass — `strand_mass`, `σ_eff`, Planck mass chain (`particle_phys14 … 17`)

* `strand_mass(N, rep, name)`: `m = m₀ |N + δ|`; charm: `m = 2 N m₀`, `δ = 0`.
* antiparticle: `N_anti = −N`, `m_anti = |−N + (−δ)| m₀`; charm `m_anti = |2N| m₀`.
* `σ_eff = √(unc² + (σ_{m₀}|N|)² [+ σ_th²])`, `σ_{m₀} = (G_unc/2G) m₀`, `z = Δ/σ_eff`, `inside ↔ |Δ| ≤ σ_eff`.
* `M_Pl = √(ħc/G)`, `M*_Pl = M_Pl/√(8π)`.

Statements proved: `strandMass_anti`; `charm_mass`; `charm_N_total`; `sigmaEff_ge_unc`;
`sigmaEff_ge_sigmaM0`; `sigmaEff_pos`; `inside_iff_abs_z_le_one`; `sigmaM0_rel_bounds`;
`mPlStar_sq`; `eight_pi_gt`.
-/

namespace YMEP.Strand

open Real

noncomputable def strandMass (m0 N d : ℝ) : ℝ := m0 * |N + d|

theorem strandMass_anti (m0 N d : ℝ) : strandMass m0 (-N) (-d) = strandMass m0 N d := by
  unfold strandMass
  rw [show -N + -d = -(N + d) by ring, abs_neg]

/-- charm: `2 N m₀`. -/
def charmMass (m0 N : ℝ) : ℝ := 2 * N * m0

theorem charm_mass (m0 : ℝ) : charmMass m0 1247 = 2494 * m0 := by
  unfold charmMass; ring

theorem charm_N_total : 2 * 1247 = 2494 := by norm_num

/-- `σ_eff = √(unc² + (σ_{m₀}·N)²)`. -/
noncomputable def sigmaEff (unc σm0 N : ℝ) : ℝ := sqrt (unc ^ 2 + (σm0 * N) ^ 2)

/-- with the electron's extra term `σ_th`. -/
noncomputable def sigmaEffE (unc σm0 N σth : ℝ) : ℝ := sqrt (unc ^ 2 + (σm0 * N) ^ 2 + σth ^ 2)

theorem sigmaEff_ge_unc (unc σm0 N : ℝ) : |unc| ≤ sigmaEff unc σm0 N := by
  unfold sigmaEff
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg (σm0 * N)])

theorem sigmaEff_ge_sigmaM0 (unc σm0 N : ℝ) : |σm0 * N| ≤ sigmaEff unc σm0 N := by
  unfold sigmaEff
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg unc])

theorem sigmaEff_pos {unc : ℝ} (σm0 N : ℝ) (h : 0 < unc) : 0 < sigmaEff unc σm0 N := by
  unfold sigmaEff
  apply sqrt_pos.mpr
  positivity

theorem sigmaEffE_ge_sigmaEff (unc σm0 N σth : ℝ) : sigmaEff unc σm0 N ≤ sigmaEffE unc σm0 N σth := by
  unfold sigmaEff sigmaEffE
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg σth])

/-- `inside = |Δ| ≤ σ_eff`  ⇔  `|z| ≤ 1`, `z = Δ/σ_eff`. -/
theorem inside_iff_abs_z_le_one {Δ σ : ℝ} (hσ : 0 < σ) : |Δ| ≤ σ ↔ |Δ / σ| ≤ 1 := by
  rw [abs_div, abs_of_pos hσ, div_le_one hσ]

/-- `σ_{m₀}/m₀ = ½ G_unc/G` with `G = 6.67430e-11`, `G_unc = 0.00015e-11`. -/
theorem sigmaM0_rel_bounds :
    (1.12e-5 : ℝ) < (0.5 : ℝ) * 0.00015e-11 / 6.67430e-11 ∧ (0.5 : ℝ) * 0.00015e-11 / 6.67430e-11 < (1.13e-5 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- `M_Pl = √(ħc/G)`, `M*_Pl = M_Pl/√(8π)`. -/
noncomputable def mPl (ħ c G : ℝ) : ℝ := sqrt (ħ * c / G)
noncomputable def mPlStar (ħ c G : ℝ) : ℝ := mPl ħ c G / sqrt (8 * π)

theorem mPlStar_sq {ħ c G : ℝ} (h : 0 ≤ ħ * c / G) : mPlStar ħ c G ^ 2 = ħ * c / G / (8 * π) := by
  unfold mPlStar mPl
  rw [div_pow, sq_sqrt h, sq_sqrt (by positivity)]

theorem eight_pi_gt : (8 : ℝ) * π > 25 := by
  have := pi_gt_d2; linarith

end YMEP.Strand
