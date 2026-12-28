import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import YMEP.AlphaParams
import YMEP.M0FirstPrinciples

/-!
# YMEP.RadiativeBridge — the radiative factor `1 + α(1−D)` and the geometric factor `cos²(π/N_c)` (§3.4–3.6; row D8)

Statements proved: `overlap_sq_eq_cos_sq`, `inner_unit_vectors`, `cos_sq_pi_div_ten_value`, `cos_sq_pi_div_mem`, `loop_factor_eq`,
`loop_factor_expand`, `loop_factor_pos`, `f_rad_decomposition`, `f_rad_is_bracket`, `f_rad_gt_one`.
-/

namespace YMEP.Radiative

open Real

theorem overlap_sq_eq_cos_sq (θ : ℝ) : ((1 : ℝ) * cos θ + 0 * sin θ) ^ 2 = cos θ ^ 2 := by ring

/-- the overlap of two unit vectors separated by `θ` in the Euclidean plane, as an inner product. -/
theorem inner_unit_vectors (θ : ℝ) :
    inner ℝ (!₂[cos θ, sin θ] : EuclideanSpace ℝ (Fin 2)) (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = cos θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem cos_sq_pi_div_ten_value : cos (π / 10) ^ 2 = (5 + √5) / 8 := YMEP.M0.cos_sq_pi_div_ten

/-- the geometric weight for an `n`-fold structure lies in `(0, 1]` for `n ≥ 3`. -/
theorem cos_sq_pi_div_mem {n : ℝ} (hn : 3 ≤ n) : 0 < cos (π / n) ^ 2 ∧ cos (π / n) ^ 2 ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have h1 : 0 < cos (π / n) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < π / n := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]
  exact ⟨by positivity, Real.cos_sq_le_one _⟩

theorem loop_factor_eq (α D : ℝ) : 1 + α * (1 - D) = 1 + α * 1 - α * D := by ring

theorem loop_factor_expand (α Lk D : ℝ) : 1 + α * (Lk - D) = 1 + α * Lk - α * D := by ring

theorem loop_factor_pos {α D : ℝ} (hαD : α * D < 1 + α) : 0 < 1 + α * (1 - D) := by nlinarith

/-- the full radiative factor `f_rad = 1 + α · c · β₂`. -/
noncomputable def fRad (α c β₂ : ℝ) : ℝ := 1 + α * c * β₂

theorem f_rad_decomposition (α c β₂ : ℝ) : fRad α c β₂ - 1 = α * c * β₂ := by unfold fRad; ring

theorem f_rad_is_bracket (α c : ℝ) (D : ℕ) :
    fRad α c (1 + α * (1 - D)) = 1 + α * c * (1 + α * (1 - D)) := rfl

theorem f_rad_gt_one {α c β₂ : ℝ} (hα : 0 < α) (hc : 0 < c) (hβ : 0 < β₂) : 1 < fRad α c β₂ := by
  unfold fRad; nlinarith [mul_pos (mul_pos hα hc) hβ]

/-- the cited statements a derivation of `f_rad` from the mesh would have to establish (targets, not proved). -/
structure RadiativeHypotheses where
  /-- the geometric weight multiplying the loop factor -/
  weight : ℝ
  /-- transport of the 2+1-dimensional exactness (Coleman–Hill) to the 3+1-dimensional factor -/
  transport_applies : Prop
  /-- the one-loop soliton spectral defect `ΔE = −ħγ²/(πd)` -/
  soliton_defect : Prop


/-! ### The geometric weight as a Jones index; the Kauffman level `r = 12` is a different number

Retrieved (agent-reach/Exa, 2026-10-31, CITED): the Temperley–Lieb loop weight is `d = 2cos(π/k)` (quant-ph/0605004); Jones' index values are `4cos²(π/n)`.
So `cos²(π/N_c) = d²/4 = (Jones index)/4` with `n = N_c`. -/

noncomputable def jonesIndex (n : ℝ) : ℝ := 4 * cos (π / n) ^ 2

theorem tl_loop_weight_sq (n : ℝ) : (2 * cos (π / n)) ^ 2 = jonesIndex n := by unfold jonesIndex; ring

theorem cos_sq_eq_index_div_four (n : ℝ) : cos (π / n) ^ 2 = jonesIndex n / 4 := by unfold jonesIndex; ring

theorem jonesIndex_ten : jonesIndex 10 = (5 + √5) / 2 := by
  unfold jonesIndex; rw [YMEP.M0.cos_sq_pi_div_ten]; ring

theorem jonesIndex_le_four (n : ℝ) : jonesIndex n ≤ 4 := by
  unfold jonesIndex; nlinarith [Real.cos_sq_le_one (π / n)]

/-- the draft's §4.1 uses the Kauffman bracket at level `r = k + 2 = 12` (`N_c = k = 10`); its loop weight gives `cos²(π/12) = (2 + √3)/4`. -/
theorem cos_sq_pi_div_twelve : cos (π / 12) ^ 2 = (2 + √3) / 4 := by
  have h : cos (π / 12) ^ 2 = (1 + cos (2 * (π / 12))) / 2 := by
    rw [Real.cos_sq (π / 12)]; ring
  rw [h, show 2 * (π / 12) = π / 6 by ring, Real.cos_pi_div_six]; ring

/-- the weight at the Kauffman level `r = 12` (which equals the mesh coordination number `z = 12`, `MeshInt.kauffman_level_is_coordination`) is not the weight at
`n = N_c = 10`.  Both numbers occur in the draft (§4.1 uses `r = 12`, §3.5 uses `cos²(π/10)`); which of them multiplies the radiative bracket is a mapping that the
companion Lean does not fix (its `mesh_integers` gives `k = z − 2 = 10`, `D = z − 1 = 11`, not the angle). -/
theorem kauffman_r12_ne_geom : cos (π / 12) ^ 2 ≠ cos (π / 10) ^ 2 := by
  intro h
  have hp := Real.pi_pos
  have h1 : cos (π / 10) < cos (π / 12) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith)
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have h2 : 0 < cos (π / 10) := Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hp (by norm_num : (0:ℝ) < 10)], by linarith⟩
  nlinarith

/-- Scope of the Coleman–Hill theorem as retrieved (hep-th/9408091, Coleman & Hill 1985): parity-odd vacuum polarization at zero momentum, abelian gauge
theories in 2+1 dimensions.  `ColemanHillScope d` records the spacetime dimension of the retrieved statement; `3+1` is the dimension of §3.4. -/
def ColemanHillScope (spacetimeDim : ℕ) : Prop := spacetimeDim = 3

theorem coleman_hill_outside_scope_3p1 : ¬ ColemanHillScope 4 := by
  unfold ColemanHillScope; decide


/-! ### The loop factor from the QED one-loop running -/

/-- the one-loop running coupling for `N` Dirac fermions. -/
noncomputable def alphaRun (α0 N L : ℝ) : ℝ := α0 / (1 + α0 * N * L / (3 * π))

theorem alphaRun_inv {α0 N L : ℝ} (hα : α0 ≠ 0) (_h : 1 + α0 * N * L / (3 * π) ≠ 0) :
    1 / alphaRun α0 N L = 1 / α0 + N * L / (3 * π) := by
  unfold alphaRun
  have hp : π ≠ 0 := pi_ne_zero
  field_simp

theorem alphaRun_ratio {α0 N L : ℝ} (hα : α0 ≠ 0) : alphaRun α0 N L / α0 = 1 / (1 + α0 * N * L / (3 * π)) := by
  unfold alphaRun
  field_simp

/-- first-order truncation: `1/(1+x) − (1−x) = x²/(1+x)`. -/
theorem first_order_gap {x : ℝ} (hx : 1 + x ≠ 0) : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by
  field_simp
  ring

/-- the draft's one-loop factor `1 − αD` is the first-order truncation with `N_f = D` exactly at the scale ratio `L = 3π`. -/
theorem draft_oneloop_iff {α0 D L : ℝ} (h : α0 * D ≠ 0) : α0 * D * L / (3 * π) = α0 * D ↔ L = 3 * π := by
  have hp : 3 * π ≠ 0 := by positivity
  rw [div_eq_iff hp]
  constructor
  · intro e
    have := mul_left_cancel₀ h (by linarith [e] : α0 * D * L = α0 * D * (3 * π))
    exact this
  · intro e; rw [e]

/-- `L = ln(Λ²/q²) = 3π` means `Λ/q = e^{3π/2} ≈ 111`; the neglected terms are `x²/(1+x)` with `x = αD`. -/
theorem neglected_terms_bounds :
    0.0059 < (YMEP.AlphaParams.alpha * 11) ^ 2 / (1 + YMEP.AlphaParams.alpha * 11) ∧
    (YMEP.AlphaParams.alpha * 11) ^ 2 / (1 + YMEP.AlphaParams.alpha * 11) < 0.006 := by
  obtain ⟨a, b⟩ := YMEP.AlphaParams.alpha_bounds
  have hpos : 0 < 1 + YMEP.AlphaParams.alpha * 11 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- two-loop spinor QED (retrieved): `β(e) = b₁ e³ + b₂ e⁵` with `b₁ = 1/(12π²)`, `b₂ = 1/(64π⁴)`. -/
noncomputable def b1 : ℝ := 1 / (12 * π ^ 2)
noncomputable def b2 : ℝ := 1 / (64 * π ^ 4)

theorem twoLoop_relative (e : ℝ) (he : e ≠ 0) : (b2 * e ^ 5) / (b1 * e ^ 3) = 3 * e ^ 2 / (16 * π ^ 2) := by
  unfold b1 b2
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- with `e² = 4πα`, the two-loop relative correction is `3α/(4π)`. -/
theorem twoLoop_relative_alpha (α : ℝ) : 3 * (4 * π * α) / (16 * π ^ 2) = 3 * α / (4 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- the draft's `+α` is `4π/3 ≈ 4.19` times the standard two-loop relative coefficient. -/
theorem draft_plus_alpha_ne_twoLoop {α : ℝ} (hα : 0 < α) : 3 * α / (4 * π) ≠ α := by
  intro h
  have hp := Real.pi_gt_three
  have : 3 * α = α * (4 * π) := by
    have h4 : (4 * π) ≠ 0 := by positivity
    field_simp at h; linarith [h]
  nlinarith

end YMEP.Radiative

