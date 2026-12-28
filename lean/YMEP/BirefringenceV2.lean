import YMEP.Birefringence
import YMEP.MeshIntegers

/-!
# YMEP.BirefringenceV2 — the birefringence angle: geometry, which `α`-forms give `0.209°`, data table with (asymmetric) pulls (§9.2)

Statements proved: `circular_superposition_linear`; `rotation_half_phase_difference`; `dispersion_split_identity`; `betaAxion_eq_half_g`, `beta_half_alpha_iff`, `beta_winding`, `beta_one_winding`; `beta_pred_bounds`; `inv_alpha_not_birefringence`; pulls `pull_ACT`, `pull_Eskilt`, `pull_Lonappan`, `pull_EskiltKomatsu22`;
`pull_asym_lower`, `pull_asym_upper`.
-/

namespace YMEP.BirefV2

open Real YMEP.AlphaParams YMEP.Birefringence

/-! ### Geometry: two circular modes superpose to a rotated linear polarization -/

/-- `E_x ∝ Re[(z₊ + z₋) e^{iu}]`, `E_y ∝ Re[i (z₊ − z₋) e^{iu}]` with `z± = e^{i(s ± d)}` equal `2cos(s+u)·(cos d, −sin d)`. -/
theorem circular_superposition_linear (s d u : ℝ) :
    cos (s + d + u) + cos (s - d + u) = 2 * cos (s + u) * cos d ∧
    -sin (s + d + u) + sin (s - d + u) = 2 * cos (s + u) * (-sin d) := by
  constructor
  · have h1 : cos (s + d + u) = cos ((s + u) + d) := by ring_nf
    have h2 : cos (s - d + u) = cos ((s + u) - d) := by ring_nf
    rw [h1, h2, cos_add, cos_sub]; ring
  · have h1 : sin (s + d + u) = sin ((s + u) + d) := by ring_nf
    have h2 : sin (s - d + u) = sin ((s + u) - d) := by ring_nf
    rw [h1, h2, sin_add, sin_sub]; ring

/-- the direction `(cos d, −sin d)` is the unit vector at angle `−d = −(φ₊ − φ₋)/2`: a helicity phase difference `Δ = φ₊ − φ₋ = 2d` rotates the plane by `Δ/2`. -/
theorem rotation_half_phase_difference (Δ : ℝ) :
    (cos (Δ / 2), -sin (Δ / 2)) = (cos (-(Δ / 2)), sin (-(Δ / 2))) := by
  simp [cos_neg, sin_neg]

/-- dispersion split of the two helicities, `ω±² = k² ± εk` (Chern–Simons-modified wave equation with constant `φ̇`): `ω₊² − ω₋² = 2εk`. -/
theorem dispersion_split_identity (k ε : ℝ) :
    (k ^ 2 + ε * k) - (k ^ 2 - ε * k) = 2 * ε * k := by ring

/-- Standard axion–photon rotation (retrieved: Eskilt & Komatsu, arXiv:2205.13962 and Murai et al. 2203.09409; Marsh et al. 2306.16355): the coupling
`−¼ g φ F F̃` with `g = α c /(2π f)` rotates the polarization plane by `β = (g/2) Δφ`.  With the axion angle `θ = φ/f` (period `2π`) this is
`β = α c Δθ /(4π)`; `c` is the anomaly coefficient.  -/
noncomputable def betaAxion (c Δθ : ℝ) : ℝ := alpha * c * Δθ / (4 * π)

theorem betaAxion_eq_half_g (c f Δφ : ℝ) (hf : f ≠ 0) :
    (alpha * c / (2 * π * f)) / 2 * Δφ = betaAxion c (Δφ / f) := by
  unfold betaAxion
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- the draft's pre-registered `β = α/2` (radians) holds exactly when `c Δθ = 2π`: one full period of the axion angle with anomaly coefficient `1`. -/
theorem beta_half_alpha_iff (c Δθ : ℝ) : betaAxion c Δθ = alpha / 2 ↔ c * Δθ = 2 * π := by
  unfold betaAxion
  have hα : 0 < alpha := by linarith [alpha_bounds.1]
  have hp : 0 < π := pi_pos
  constructor
  · intro h
    field_simp at h
    nlinarith [h]
  · intro h
    have : alpha * c * Δθ = alpha * (c * Δθ) := by ring
    rw [this, h]; field_simp; ring

/-- an integer winding `n` of the axion angle with `c = 1` gives `β = n α/2`: the prediction is an integer multiple of `α/2` (topological). -/
theorem beta_winding (n : ℕ) : betaAxion 1 (2 * π * n) = n * (alpha / 2) := by
  unfold betaAxion
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

theorem beta_one_winding : betaAxion 1 (2 * π) = alpha / 2 := by
  have := beta_winding 1
  simpa using this

/-! ### Which `α`-forms reach `0.209°` -/

theorem beta_pred_bounds : 0.20905 < toDeg (alpha / 2) ∧ toDeg (alpha / 2) < 0.20906 := by
  obtain ⟨h1, h2⟩ := alpha_bounds
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hα : alpha = 1 / 137.035999084 := rfl
  unfold toDeg
  rw [show alpha / 2 * (180 / π) = alpha * 90 / π by ring]
  rw [hα]
  constructor
  · rw [lt_div_iff₀ pi_pos]; nlinarith
  · rw [div_lt_iff₀ pi_pos]; nlinarith

/-- Appendix E of the draft says `β = 1/α = 0.209°`: `1/α` radians is thousands of degrees, so that sentence cannot be literal. -/
theorem inv_alpha_not_birefringence : 7000 < toDeg (1 / alpha) := by
  have hα : 1 / alpha = 137.035999084 := inv_alpha_value
  have p2 := pi_lt_d6
  unfold toDeg
  rw [hα]
  rw [show (137.035999084 : ℝ) * (180 / π) = 137.035999084 * 180 / π by ring, lt_div_iff₀ pi_pos]
  nlinarith

/-- `α` radians is `0.418°`, `2α` is `0.836°`: only the half-`α` form gives `0.209°`. -/
theorem only_half_alpha : ¬ (0.20905 < toDeg alpha ∧ toDeg alpha < 0.20906) := by
  intro ⟨h1, _⟩
  have := (beta_alpha_deg_bounds).1
  have h := beta_pred_bounds
  unfold toDeg at *
  have e : alpha * (180 / π) = 2 * (alpha / 2 * (180 / π)) := by ring
  rw [e] at h1
  linarith [h.1, h.2]

/-! ### Data table with one pull function (asymmetric errors) -/

/-- pull of an observation `obs +σ₊ −σ₋` against a prediction: use the error on the side of the prediction. -/
noncomputable def pullAsym (pred obs σp σm : ℝ) : ℝ := if pred ≤ obs then (obs - pred) / σm else (obs - pred) / σp

theorem pull_asym_lower {pred obs σp σm : ℝ} (h : pred ≤ obs) : pullAsym pred obs σp σm = (obs - pred) / σm := by
  simp [pullAsym, h]

theorem pull_asym_upper {pred obs σp σm : ℝ} (h : obs < pred) : pullAsym pred obs σp σm = (obs - pred) / σp := by
  simp [pullAsym, not_le.mpr h]

/-- the four rows of §9.2 (degrees): ACT DR6, Eskilt 2026, Lonappan 2026 (symmetric), Eskilt–Komatsu 2022 (asymmetric). -/
structure BRow where
  name : String
  obs : ℚ
  sp : ℚ
  sm : ℚ

def rowsB : List BRow :=
  [⟨"ACT DR6", 215 / 1000, 74 / 1000, 74 / 1000⟩, ⟨"Eskilt 2026", 277 / 1000, 57 / 1000, 57 / 1000⟩,
   ⟨"Lonappan 2026", 37 / 100, 12 / 100, 12 / 100⟩, ⟨"WMAP+Planck 2022", 342 / 1000, 94 / 1000, 91 / 1000⟩]

noncomputable def pullRow (r : BRow) : ℝ := pullAsym (toDeg (alpha / 2)) r.obs r.sp r.sm

theorem pull_ACT : 0.080 < pullRow ⟨"ACT DR6", 215 / 1000, 74 / 1000, 74 / 1000⟩ ∧
    pullRow ⟨"ACT DR6", 215 / 1000, 74 / 1000, 74 / 1000⟩ < 0.081 := by
  obtain ⟨h1, h2⟩ := beta_pred_bounds
  unfold pullRow
  rw [pull_asym_lower (by simp; linarith)]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem pull_Eskilt : 1.19 < pullRow ⟨"Eskilt 2026", 277 / 1000, 57 / 1000, 57 / 1000⟩ ∧
    pullRow ⟨"Eskilt 2026", 277 / 1000, 57 / 1000, 57 / 1000⟩ < 1.20 := by
  obtain ⟨h1, h2⟩ := beta_pred_bounds
  unfold pullRow
  rw [pull_asym_lower (by simp; linarith)]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem pull_Lonappan : 1.34 < pullRow ⟨"Lonappan 2026", 37 / 100, 12 / 100, 12 / 100⟩ ∧
    pullRow ⟨"Lonappan 2026", 37 / 100, 12 / 100, 12 / 100⟩ < 1.35 := by
  obtain ⟨h1, h2⟩ := beta_pred_bounds
  unfold pullRow
  rw [pull_asym_lower (by simp; linarith)]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem pull_EskiltKomatsu22 : 1.46 < pullRow ⟨"WMAP+Planck 2022", 342 / 1000, 94 / 1000, 91 / 1000⟩ ∧
    pullRow ⟨"WMAP+Planck 2022", 342 / 1000, 94 / 1000, 91 / 1000⟩ < 1.47 := by
  obtain ⟨h1, h2⟩ := beta_pred_bounds
  unfold pullRow
  rw [pull_asym_lower (by simp; linarith)]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith


/-! ### The anomaly coefficient and the winding as mesh readouts (in-house Lean, trusted)

Mesh Lean: `MeshEPDimensions.primitive_linking` (primitive ribbon linking `= 1`) and `mesh_framed_cycle` (`Tw = n` for every integer `n`).  Reading `c := Lk` and the
axion-angle excursion as one primitive winding `Δθ = 2π·1` gives the draft's prediction with no free number. -/

theorem beta_from_primitive_winding :
    betaAxion (YMEP.MeshInt.meshReadouts.linking : ℝ) (2 * π * 1) = alpha / 2 := by
  have h := beta_one_winding
  simpa [YMEP.MeshInt.meshReadouts] using h

/-- for `n` primitive windings the angle is `n α/2` (`n = 2` would be `0.418°`).  No selection of `n` by the data is claimed: the measured angle is dominated by the
polarization-angle calibration (draft §9.2: `0.03°–0.08°`), so these are comparisons of numbers, not tests. -/
theorem beta_n_windings_deg (n : ℕ) : toDeg (betaAxion 1 (2 * π * n)) = n * toDeg (alpha / 2) := by
  rw [beta_winding]; unfold toDeg; ring

theorem two_windings_exceed_data : 0.41 < toDeg (betaAxion 1 (2 * π * 2)) := by
  have h := beta_n_windings_deg 2
  have := beta_pred_bounds.1
  push_cast at h
  rw [h]
  linarith


/-! ### Quantization: `α/2` is the smallest non-zero rotation -/

theorem beta_integer_multiple (c n : ℤ) : betaAxion (c : ℝ) (2 * π * n) = ((c * n : ℤ) : ℝ) * (alpha / 2) := by
  unfold betaAxion
  have hp : π ≠ 0 := pi_ne_zero
  push_cast
  field_simp
  ring

/-- every attainable rotation is an integer multiple of `α/2`; the smallest positive one is `α/2` itself. -/
theorem beta_min_positive (k : ℤ) (hk : 0 < k) : alpha / 2 ≤ (k : ℝ) * (alpha / 2) := by
  have hα : 0 < alpha := by linarith [alpha_bounds.1]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- pulls of two quanta (`0.418°`) against the three data rows of §9.2: arithmetic only, no inference about the prediction. -/
theorem two_quanta_pull_ACT : 2.7 < (toDeg alpha - 0.215) / 0.074 := by
  have := beta_alpha_deg_bounds.1
  rw [lt_div_iff₀ (by norm_num)]; linarith

theorem two_quanta_pull_Eskilt : 2.4 < (toDeg alpha - 0.277) / 0.057 := by
  have := beta_alpha_deg_bounds.1
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- pull of the conditional Lonappan value against two quanta (a comparison of numbers; calibration systematics dominate all three rows). -/
theorem two_quanta_pull_Lonappan : (toDeg alpha - 0.37) / 0.12 < 0.5 := by
  have := beta_alpha_deg_bounds.2
  rw [div_lt_iff₀ (by norm_num)]; linarith

/-- zero quanta (no rotation) against the same rows. -/
theorem zero_quanta_pull_ACT : (2.9 : ℝ) < (0.215 - 0) / 0.074 := by
  rw [lt_div_iff₀ (by norm_num)]; norm_num

theorem zero_quanta_pull_Eskilt : (4.8 : ℝ) < (0.277 - 0) / 0.057 := by
  rw [lt_div_iff₀ (by norm_num)]; norm_num

end YMEP.BirefV2

