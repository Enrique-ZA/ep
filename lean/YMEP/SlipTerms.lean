import YMEP.FKBridge
import YMEP.PNBridge
import YMEP.PhaseSlip
import YMEP.BreitWigner
import YMEP.HandTypedAudit
import YMEP.CrystalDerivations

/-!
# YMEP.SlipTerms — D10: knot charge → kink charge, the Friedel amplitude/wavenumber product, and the certified `δ_PN` chain
-/

namespace YMEP.SlipTerms

open Real

/-! ### knot charge → kink charge -/

/-- number of crossings of a braid word. -/
def crossingCount (w : List ℤ) : ℕ := w.length

/-- the word `σ^N` of the `(2,N)` torus knot. -/
def torusWord (N : ℕ) : List ℤ := List.replicate N 1

theorem crossingCount_torus (N : ℕ) : crossingCount (torusWord N) = N := by
  simp [crossingCount, torusWord]

/-- a kink for each crossing: the train has total rise `2π N`, and `N = Σ crossing signs`. -/
theorem knot_kink_charge (N : ℕ) (x : ℕ → ℝ) :
    Filter.Tendsto (YMEP.FK.kinkTrain (crossingCount (torusWord N)) x) Filter.atTop
        (nhds (2 * π * (YMEP.PNBridge.signSum N : ℝ))) ∧
      Filter.Tendsto (YMEP.FK.kinkTrain (crossingCount (torusWord N)) x) Filter.atBot (nhds 0) := by
  rw [crossingCount_torus, YMEP.PNBridge.signSum_eq]
  simpa using YMEP.FK.kinkTrain_charge N x

/-- the Peierls–Nabarro term as a function of the kink (= crossing) number. -/
theorem deltaPN_via_crossings (α n : ℝ) (N : ℕ) (hN : (N : ℝ) ≠ 0) :
    YMEP.AlphaParams.deltaPN α n (crossingCount (torusWord N)) =
      -(1 + α * (n + π)) * YMEP.PNBridge.ringSlip 2 (n / N) := by
  rw [crossingCount_torus]
  exact YMEP.PNBridge.deltaPN_eq_ringSlip α n N hN

/-! ### the Friedel amplitude and wavenumber -/

/-- `A_F K_F = (3√3/4)/R`: `ξ` cancels. -/
theorem friedel_slope {ξ R : ℝ} (hξ : ξ ≠ 0) (hR : R ≠ 0) :
    (1 / ξ) * (1 / R) * √(3 / 4) * (3 / 2 * ξ) = (3 * √3 / 4) / R := by
  have h : √(3 / 4 : ℝ) = √3 / 2 := by
    rw [show (3 / 4 : ℝ) = (√3 / 2) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [h]
  field_simp
  ring

/-- the constant: `(3/2)·√(3/4) = 2·(3/4)·√(3/4) = 3√3/4`. -/
theorem friedel_const : (3 / 2 : ℝ) * √(3 / 4) = 2 * ((3 / 4) * √(3 / 4)) := by ring

theorem K_F_readings :
    (1 / 2 : ℝ) + 1 = 3 / 2 ∧ 2 * ((1 / 2 : ℝ) * (1 / 2 + 1)) = 3 / 2 ∧ (3 : ℝ) / 2 = 3 / 2 ∧
    ∀ j : ℝ, j + 1 = 2 * (j * (j + 1)) ↔ j = 1 / 2 ∨ j = -1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun j => ?_⟩
  constructor
  · intro h
    have : (j + 1) * (2 * j - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> norm_num

/-! ### `K_F`: zero-point phase of the `d` spatial modes -/

/-- zero-point sum of `d` modes of quantum `ω`. -/
noncomputable def zeroPoint (d : ℕ) (ω : ℝ) : ℝ := ∑ _i : Fin d, ω / 2

theorem zeroPoint_eq (d : ℕ) (ω : ℝ) : zeroPoint d ω = d / 2 * ω := by
  simp [zeroPoint]; ring

/-- with the mesh spatial dimension the zero-point phase per unit winding is `K_F = 3ξ/2`. -/
theorem K_F_zero_point (ξ : ℝ) : zeroPoint YMEP.MeshInt.meshReadouts.spatial ξ = 3 / 2 * ξ := by
  have h : YMEP.MeshInt.meshReadouts.spatial = 3 := rfl
  rw [zeroPoint_eq, h]; norm_num

/-- the coefficient `3/2` singles out `d = 3`. -/
theorem zeroPoint_coeff_unique {ξ : ℝ} (hξ : ξ ≠ 0) (d : ℕ) : zeroPoint d ξ = 3 / 2 * ξ ↔ d = 3 := by
  rw [zeroPoint_eq]
  constructor
  · intro h
    have : (d : ℝ) / 2 = 3 / 2 := mul_right_cancel₀ hξ h
    have : (d : ℝ) = 3 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

/-! ### `A_F`: the 1-D Friedel envelope `1/(phase)` times the spin-½ magnitude -/

noncomputable def friedelRel (Θ : ℝ) : ℝ := sin Θ / Θ

theorem friedelRel_abs_le {Θ : ℝ} (h : 0 < Θ) : |friedelRel Θ| ≤ 1 / Θ := by
  unfold friedelRel
  rw [abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one Θ) h.le

/-- `A_F = |S| · (envelope amplitude `1/(ξ R)`)`. -/
theorem AF_envelope {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R) :
    YMEP.PhaseSlip.AFriedel ξ (1 / R) = √(3 / 4) * (1 / (ξ * R)) := by
  unfold YMEP.PhaseSlip.AFriedel
  field_simp

/-- with the closure ratio: `A_F = √(3/4) · 1/(ξ R*)`. -/
theorem AF_closure_envelope :
    YMEP.Crystal.AF = √(3 / 4) * (1 / (YMEP.Lepton.xiB * YMEP.Lepton.Rstar)) := by
  have h := YMEP.Audit.AF_spin_magnitude
  rw [h, YMEP.Audit.casimir_half]
  push_cast
  ring

/-- the closure value of `1/R` differs from the measured `m_e/m_μ` by less than `3×10⁻⁹`. -/
theorem closure_vs_measured :
    |1 / YMEP.Lepton.Rstar - 0.51099895 / 105.6583745| < 3e-9 := by
  obtain ⟨h1, h2⟩ := YMEP.Lepton.Rstar_bounds
  have hp : 0 < YMEP.Lepton.Rstar := by linarith
  have a : 1 / (206.76839 : ℝ) < 1 / YMEP.Lepton.Rstar := one_div_lt_one_div_of_lt hp h2
  have b : 1 / YMEP.Lepton.Rstar < 1 / (206.76838 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) h1
  rw [abs_lt]
  constructor <;> norm_num at a b ⊢ <;> linarith

end YMEP.SlipTerms
