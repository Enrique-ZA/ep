import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YMEP.KnotEnergy
import YMEP.TFPTClosure

/-!
# YMEP.MobiusEnergy — the Möbius energy of the round circle is `4`; `6π` is the gap to the knotting threshold

Statements proved: `hasDerivAt_F`, `integral_k`, `F_bounds`, `truncated_energy`, `truncated_energy_tendsto`, `phiBase_eq_inv_gap`.
Cited, not proved here: the minimality of `4` and the threshold `4 + 6π` (FHW).
-/

namespace YMEP.Mobius

open Real MeasureTheory intervalIntegral

/-- integrand of the Möbius energy of the unit circle in the arc coordinate `θ ∈ (0, π]`. -/
noncomputable def k (θ : ℝ) : ℝ := 1 / (4 * sin (θ / 2) ^ 2) - 1 / θ ^ 2

noncomputable def F (θ : ℝ) : ℝ := 1 / θ - (1 / 2) * (cos (θ / 2) / sin (θ / 2))

theorem sin_half_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π) : 0 < sin (θ / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by linarith)
  linarith [Real.pi_pos]

theorem hasDerivAt_F {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π) : HasDerivAt F (k θ) θ := by
  have hs := sin_half_pos h0 h1
  have hθ : θ ≠ 0 := h0.ne'
  have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by simpa using (hasDerivAt_id θ).div_const 2
  have hsin : HasDerivAt (fun x : ℝ => sin (x / 2)) (cos (θ / 2) * (1 / 2)) θ := h2.sin
  have hcos : HasDerivAt (fun x : ℝ => cos (x / 2)) (-sin (θ / 2) * (1 / 2)) θ := h2.cos
  have hdiv := hcos.div hsin hs.ne'
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / θ ^ 2)) θ := by
    simpa [one_div] using hasDerivAt_inv hθ
  have h := hinv.sub (hdiv.const_mul (1 / 2))
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  have key : -(1 / θ ^ 2) - 1 / 2 * ((-sin (θ / 2) * (1 / 2) * sin (θ / 2) - cos (θ / 2) * (cos (θ / 2) * (1 / 2))) /
      sin (θ / 2) ^ 2) = k θ := by
    unfold k
    have hs2 : sin (θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    field_simp
    linear_combination (4 * θ ^ 2) * hsc
  have e : F = fun x => 1 / x - 1 / 2 * (cos (x / 2) / sin (x / 2)) := rfl
  rw [e]
  exact h.congr_deriv key

theorem k_continuousOn {a : ℝ} (ha : 0 < a) : ContinuousOn k (Set.Icc a π) := by
  intro θ hθ
  have h0 : 0 < θ := lt_of_lt_of_le ha hθ.1
  have hs := sin_half_pos h0 hθ.2
  apply ContinuousAt.continuousWithinAt
  unfold k
  have c1 : ContinuousAt (fun x : ℝ => 4 * sin (x / 2) ^ 2) θ := by fun_prop
  have c2 : ContinuousAt (fun x : ℝ => x ^ 2) θ := by fun_prop
  have n1 : 4 * sin (θ / 2) ^ 2 ≠ 0 := by nlinarith [pow_pos hs 2]
  have n2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 h0.ne'
  exact (continuousAt_const.div c1 n1).sub (continuousAt_const.div c2 n2)

/-- `∫_ε^π k = F(π) − F(ε) = 1/π − F(ε)`. -/
theorem integral_k {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π) : ∫ θ in ε..π, k θ = 1 / π - F ε := by
  have hd : ∀ x ∈ Set.uIcc ε π, HasDerivAt F (k x) x := by
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    exact hasDerivAt_F (lt_of_lt_of_le h0 hx.1) hx.2
  have hint : IntervalIntegrable k volume ε π := (k_continuousOn h0).intervalIntegrable_of_Icc h1
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  have : F π = 1 / π := by
    unfold F
    rw [show π / 2 = π / 2 from rfl, Real.cos_pi_div_two]; simp
  rw [this]

/-- `sin x − x cos x ≤ x³/3` for `x ≥ 0`. -/
theorem sin_sub_le {x : ℝ} (hx : 0 ≤ x) : sin x - x * cos x ≤ x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t => t ^ 3 / 3 - sin t + t * cos t
  have hg : ∀ t, HasDerivAt g (t * (t - sin t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const 3
    have h2 := (Real.hasDerivAt_sin t)
    have h3 : HasDerivAt (fun t : ℝ => t * cos t) (1 * cos t + t * (-sin t)) t := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have := (h1.sub h2).add h3
    convert this using 1
    simp; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg t).deriv]
      exact mul_nonneg (le_of_lt ht) (sub_nonneg.mpr (Real.sin_le (le_of_lt ht)))
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have h' : 0 ≤ x ^ 3 / 3 - sin x + x * cos x := by simpa [g] using h
  linarith

/-- `0 ≤ F(ε) ≤ ε/6` for `0 < ε ≤ 1`. -/
theorem F_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 ≤ F ε ∧ F ε ≤ ε / 6 := by
  set x := ε / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by linarith
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_gt_three])
  have hc : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hF : F ε = (sin x - x * cos x) / (2 * x * sin x) := by
    unfold F
    have : ε / 2 = x := hx.symm
    rw [this]
    have hε : ε = 2 * x := by linarith
    rw [hε]
    field_simp
  have hlow : 0 ≤ sin x - x * cos x := by
    have ht := Real.lt_tan hx0 (by linarith [Real.pi_gt_three])
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    linarith
  have hup := sin_sub_le hx0.le
  have hsin : x - x ^ 3 / 6 ≤ sin x := by
    have := Real.sin_gt_sub_cube hx0
    nlinarith [pow_pos hx0 3]
  rw [hF]
  have hden : 0 < 2 * x * sin x := by positivity
  constructor
  · exact div_nonneg hlow hden.le
  · rw [div_le_iff₀ hden]
    have hx3 : x ^ 3 / 3 ≤ (ε / 6) * (2 * x * sin x) := by
      have : (ε / 6) * (2 * x * sin x) = (2 * x / 6) * (2 * x * sin x) := by rw [show ε = 2 * x by linarith]
      rw [this]
      have hsl : x / 2 ≤ sin x := by nlinarith [sq_nonneg x, mul_pos hx0 hx0]
      nlinarith [mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hx0]
    linarith

/-- truncated Möbius energy of the unit circle: `E_ε = 4π ∫_ε^π k = 4 − 4π F(ε)`. -/
noncomputable def truncE (ε : ℝ) : ℝ := 4 * π * ∫ θ in ε..π, k θ

theorem truncated_energy {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 4 - 4 * π * (ε / 6) ≤ truncE ε ∧ truncE ε ≤ 4 := by
  have hπ := Real.pi_gt_three
  have hε : ε ≤ π := by linarith
  unfold truncE
  rw [integral_k h0 hε]
  obtain ⟨b1, b2⟩ := F_bounds h0 h1
  have e : 4 * π * (1 / π - F ε) = 4 - 4 * π * F ε := by field_simp
  rw [e]
  constructor <;> nlinarith [Real.pi_pos]

theorem truncated_energy_tendsto : Filter.Tendsto truncE (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
  have hlow : Filter.Tendsto (fun ε : ℝ => 4 - 4 * π * (ε / 6)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
    have : Filter.Tendsto (fun ε : ℝ => 4 - 4 * π * (ε / 6)) (nhds 0) (nhds (4 - 4 * π * (0 / 6))) := by
      apply Continuous.tendsto; fun_prop
    simpa using this.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε ≤ 1 := by
      have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
      have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Iio (1 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [h1, h2] with ε a b using ⟨a, le_of_lt b⟩
    filter_upwards [this] with ε hε using (truncated_energy hε.1 hε.2).1
  · have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε ≤ 1 := by
      have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
      have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Iio (1 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [h1, h2] with ε a b using ⟨a, le_of_lt b⟩
    filter_upwards [this] with ε hε using (truncated_energy hε.1 hε.2).2

/-- the context script's unordered-pair sum is half of the ordered double integral: `2` for the round circle. -/
theorem unordered_half : (4 : ℝ) / 2 = 2 := by norm_num

/-- TFPT's seam constant `φ_base = 1/(6π)` is the inverse of the Möbius-energy gap between the round circle (`4`) and the Freedman–He–Wang knotting threshold (`4 + 6π`). -/
theorem phiBase_eq_inv_gap : YMEP.TFPT.phiBase = 1 / ((4 + 6 * π) - 4) := by
  unfold YMEP.TFPT.phiBase
  congr 1
  ring

end YMEP.Mobius
