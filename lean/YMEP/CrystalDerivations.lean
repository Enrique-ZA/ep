import YMEP.OperatorStructures
import YMEP.AlphaParams
import YMEP.PNBridge
import YMEP.CrystalParamsNumerics

/-!
# YMEP.CrystalDerivations — D9: structure of `ξ`, `φ_geom` and `φ_Zak`
-/

namespace YMEP.CrystalDer

open Real

/-! ### The tension `ξ` as `α` minus the weighted first-order Sommerfeld correction -/

/-- strand tension with Berry weight `w`: `ξ_w = α(1 − πα w)`. -/
noncomputable def xiW (α w : ℝ) : ℝ := α * (1 - α * π * w)

theorem weight_one : Complex.normSq (YMEP.Ops.amp 1 1) = 1 := by
  unfold YMEP.Ops.amp
  simp [Complex.normSq_apply]

theorem weight_neg_one : Complex.normSq (YMEP.Ops.amp 1 (-1)) = 0 := by
  unfold YMEP.Ops.amp
  simp

theorem weight_zeta : Complex.normSq (YMEP.Ops.amp 1 YMEP.M0.zeta10) = cos (π / 10) ^ 2 :=
  YMEP.Ops.normSq_amp_one_ten

theorem xiW_one (α : ℝ) : xiW α 1 = YMEP.AlphaParams.xi α := by
  unfold xiW YMEP.AlphaParams.xi; ring

theorem xiW_zero (α : ℝ) : xiW α 0 = α := by unfold xiW; ring

theorem xiW_zeta (α : ℝ) : xiW α (cos (π / 10) ^ 2) = α * (1 - α * π * cos (π / 10) ^ 2) := rfl

/-- `ξ_w = α(1 − w (S − 1))` with the first-order Sommerfeld factor `S = 1 + πα` (`v = 1`). -/
theorem xiW_sommerfeld (α w : ℝ) : xiW α w = α * (1 - w * ((1 + π * α) - 1)) := by
  unfold xiW; ring

theorem cos_sq_pi_div_ten_pos_lt : 0 < cos (π / 10) ^ 2 ∧ cos (π / 10) ^ 2 < 1 := by
  have hs : 0 < sin (π / 10) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < cos (π / 10) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have := Real.sin_sq_add_cos_sq (π / 10)
  constructor <;> nlinarith [mul_pos hs hs, mul_pos hc hc]

/-- the three tensions in order: weight `1` (`c = π`) < weight `cos²(π/10)` (v2) < weight `0` (`ξ = α`). -/
theorem xiW_order {α : ℝ} (hα : 0 < α) :
    xiW α 1 < xiW α (cos (π / 10) ^ 2) ∧ xiW α (cos (π / 10) ^ 2) < xiW α 0 := by
  obtain ⟨h0, h1⟩ := cos_sq_pi_div_ten_pos_lt
  have hp := Real.pi_pos
  have hq : 0 < α * α * π := by positivity
  unfold xiW
  constructor <;> nlinarith

/-! ### `φ_geom`: the SU(2)_k conformal weight -/

/-- SU(2)_k WZW conformal weight of spin `j`. -/
noncomputable def hWZW (j k : ℝ) : ℝ := j * (j + 1) / (k + 2)

theorem phiBoson_wzw {n : ℝ} (hn : n + 2 ≠ 0) : YMEP.AlphaParams.phiBoson n = 4 * hWZW (1 / 2) n - 1 := by
  unfold YMEP.AlphaParams.phiBoson hWZW
  field_simp
  ring

theorem phiBoson_one : YMEP.AlphaParams.phiBoson 1 = 0 := by
  unfold YMEP.AlphaParams.phiBoson; norm_num

theorem phiBoson_eq_zero_iff {n : ℝ} (hn : n + 2 ≠ 0) : YMEP.AlphaParams.phiBoson n = 0 ↔ n = 1 := by
  unfold YMEP.AlphaParams.phiBoson
  rw [neg_div, neg_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hn
  · intro h; left; linarith

theorem phiBoson_ten_wzw : hWZW (1 / 2) 10 = 1 / 16 ∧ YMEP.AlphaParams.phiBoson 10 = -3 / 4 ∧ (10 : ℝ) + 2 = 12 := by
  refine ⟨?_, YMEP.AlphaParams.phiBoson_ten, by norm_num⟩
  unfold hWZW; norm_num

theorem hWZW_level_one : hWZW (1 / 2) 1 = 1 / 4 := by unfold hWZW; norm_num

/-! ### `φ_Zak`: per-bond phase -/

theorem phiZak_per_bond (α n : ℝ) :
    YMEP.AlphaParams.phiZak α n = n * (((1 + √α) ^ 2 - 1) / 2) := by
  unfold YMEP.AlphaParams.phiZak; ring

/-! ### `φ_Zak` as `N_c` times the Green–Lagrange strain of a bond stretched by `√α` -/

/-- Green–Lagrange strain of a uniaxial stretch `λ`. -/
noncomputable def greenLagrange (lam : ℝ) : ℝ := (lam ^ 2 - 1) / 2

theorem greenLagrange_one_add (ε : ℝ) : greenLagrange (1 + ε) = ε + ε ^ 2 / 2 := by
  unfold greenLagrange; ring

/-- the strain whose energy ratio is `α` (energy `∝ ε²`) is `√α`. -/
theorem strain_of_energy_ratio {α ε : ℝ} (hε : 0 ≤ ε) (h : ε ^ 2 = α) : ε = √α := by
  rw [← h, Real.sqrt_sq hε]

/-- `φ_Zak = N_c · E_GL(1 + √α)`: the Green–Lagrange strain of each of `N_c` bonds stretched by `√α`. -/
theorem phiZak_green (α n : ℝ) : YMEP.AlphaParams.phiZak α n = n * greenLagrange (1 + √α) := by
  rw [greenLagrange_one_add]
  unfold YMEP.AlphaParams.phiZak
  ring

/-- Green–Lagrange strain vanishes for a rigid rotation `(x₁,x₂) ↦ (c x₁ − s x₂, s x₁ + c x₂)`, `c² + s² = 1`. -/
theorem greenLagrange_rotation {c s x₁ x₂ : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (((c * x₁ - s * x₂) ^ 2 + (s * x₁ + c * x₂) ^ 2) - (x₁ ^ 2 + x₂ ^ 2)) / 2 = 0 := by
  have : (c * x₁ - s * x₂) ^ 2 + (s * x₁ + c * x₂) ^ 2 = (c ^ 2 + s ^ 2) * (x₁ ^ 2 + x₂ ^ 2) := by ring
  rw [this, h]; ring

/-- the linearised (infinitesimal) strain of the same rotation, `x·u/|x|²` with `u = (R − I)x`, is `c − 1`, non-zero for `c ≠ 1`. -/
theorem linear_strain_rotation (c s x₁ x₂ : ℝ) :
    x₁ * ((c * x₁ - s * x₂) - x₁) + x₂ * ((s * x₁ + c * x₂) - x₂) = (c - 1) * (x₁ ^ 2 + x₂ ^ 2) := by
  ring

/-- numerically `φ_Zak` at `N_c = 10` is ten Green–Lagrange bond strains. -/
theorem phiZak_green_ten : YMEP.Crystal.phiZak = 10 * greenLagrange (1 + √YMEP.AlphaParams.alpha) := by
  have h := phiZak_green YMEP.AlphaParams.alpha 10
  unfold YMEP.Crystal.phiZak
  rw [← h]
  unfold YMEP.AlphaParams.phiZak
  ring

end YMEP.CrystalDer
