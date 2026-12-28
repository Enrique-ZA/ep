import YMEP.StrandEnergy
import YMEP.BoundaryPhase
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From the actual strand action to complex scattering modes

RSSET sources: Lührmann–Schlag, arXiv:2106.09605v2, §§3.1–3.2,
https://arxiv.org/html/2106.09605v2 ; Miri–Heinrich–El-Ganainy–
Christodoulides, arXiv:1304.6646, equations (2)–(4),
https://arxiv.org/html/1304.6646v1 .
Only the factorization, mode transform, exceptional mode and scattering
ratios are transferred. κ is a local inverse length, not an optical scale.
Our A=∂+κ tanh(κx), A†=-∂+κ tanh(κx) are the negatives of the
source's D*, D. The oriented transmission has the inverse of EP's Cayley
phase; the sign is proved explicitly below. These are exact statements
about the second variation, with its threshold and boundary term retained.
-/

namespace YMEP.KinkDarboux

open Real Filter MeasureTheory
open scoped Topology

noncomputable def W (κ x : ℝ) : ℝ := κ * tanh (κ * x)
noncomputable def W' (κ x : ℝ) : ℝ := κ ^ 2 * YMEP.FK.sech (κ * x) ^ 2
noncomputable def V (κ x : ℝ) : ℝ := κ ^ 2 * cos (YMEP.FK.kink (κ * x))

theorem sech_tanh_identity (x : ℝ) : YMEP.FK.sech x ^ 2 + tanh x ^ 2 = 1 := by
  have h := YMEP.FK.bps_density x
  have hc := Real.cos_sq (YMEP.FK.kink x / 2)
  have he : 2 * (YMEP.FK.kink x / 2) = YMEP.FK.kink x := by ring
  rw [he, YMEP.FK.cos_half_kink] at hc
  nlinarith

theorem potential_eq (κ x : ℝ) :
    V κ x = κ ^ 2 * (1 - 2 * YMEP.FK.sech (κ * x) ^ 2) := by
  have h := YMEP.FK.bps_density (κ * x)
  unfold V
  nlinarith

theorem W_hasDeriv (κ x : ℝ) : HasDerivAt (W κ) (W' κ x) x := by
  convert ((YMEP.FK.tanh_hasDerivAt (κ * x)).comp x
    ((hasDerivAt_id x).const_mul κ)).const_mul κ using 1 <;>
    first | (funext y; dsimp [W, W']) | (dsimp [W, W']; ring)

theorem riccati_kink (κ x : ℝ) : W κ x ^ 2 - W' κ x = V κ x := by
  rw [potential_eq]
  have h := sech_tanh_identity (κ * x)
  dsimp [W, W']
  linear_combination κ ^ 2 * h

theorem riccati_free (κ x : ℝ) : W κ x ^ 2 + W' κ x = κ ^ 2 := by
  have h := sech_tanh_identity (κ * x)
  dsimp [W, W']
  linear_combination κ ^ 2 * h

/-- The second derivative in the perturbation amplitude of the original
strand density, without replacing its periodic potential. -/
theorem density_first (g φ v u w t : ℝ) :
    HasDerivAt (fun s => YMEP.StrandEnergy.density g (φ + s * u) (v + s * w))
      (g * (v + t * w) * w + sin (φ + t * u) * u) t := by
  have hv : HasDerivAt (fun s : ℝ => v + s * w) w t := by
    simpa using ((hasDerivAt_id t).mul_const w).const_add v
  have hu : HasDerivAt (fun s : ℝ => φ + s * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add φ
  convert ((hv.pow 2).const_mul (g / 2)).add (hu.cos.const_sub 1) using 1 <;>
    first | (funext y; dsimp [YMEP.StrandEnergy.density]) |
      (dsimp [YMEP.StrandEnergy.density]; ring)

theorem density_second (g φ v u w : ℝ) :
    HasDerivAt (fun t => g * (v + t * w) * w + sin (φ + t * u) * u)
      (g * w ^ 2 + cos φ * u ^ 2) 0 := by
  have hv : HasDerivAt (fun t : ℝ => v + t * w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add v
  have hu : HasDerivAt (fun t : ℝ => φ + t * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add φ
  convert ((hv.const_mul g).mul_const w).add (hu.sin.mul_const u) using 1; simp; ring

noncomputable def A (κ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv f x + (W κ x : ℂ) * f x
noncomputable def Adjoint (κ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv f x + (W κ x : ℂ) * f x

theorem A_hasDeriv {f f₁ : ℝ → ℂ} {f₂ : ℂ} (κ x : ℝ)
    (hf : ∀ y, HasDerivAt f (f₁ y) y) (hf₁ : HasDerivAt f₁ f₂ x) :
    HasDerivAt (A κ f) (f₂ + (W' κ x : ℂ) * f x + (W κ x : ℂ) * f₁ x) x := by
  have he : A κ f = fun y => f₁ y + (W κ y : ℂ) * f y := by
    funext y; rw [A, (hf y).deriv]
  rw [he]
  convert hf₁.add (((W_hasDeriv κ x).ofReal_comp).mul (hf x)) using 1; ring

theorem Adjoint_hasDeriv {f f₁ : ℝ → ℂ} {f₂ : ℂ} (κ x : ℝ)
    (hf : ∀ y, HasDerivAt f (f₁ y) y) (hf₁ : HasDerivAt f₁ f₂ x) :
    HasDerivAt (Adjoint κ f) (-f₂ + (W' κ x : ℂ) * f x + (W κ x : ℂ) * f₁ x) x := by
  have he : Adjoint κ f = fun y => -f₁ y + (W κ y : ℂ) * f y := by
    funext y; rw [Adjoint, (hf y).deriv]
  rw [he]
  convert hf₁.neg.add (((W_hasDeriv κ x).ofReal_comp).mul (hf x)) using 1; ring

theorem factor_kink {f f₁ : ℝ → ℂ} {f₂ : ℂ} (κ x : ℝ)
    (hf : ∀ y, HasDerivAt f (f₁ y) y) (hf₁ : HasDerivAt f₁ f₂ x) :
    Adjoint κ (A κ f) x = -f₂ + (V κ x : ℂ) * f x := by
  rw [Adjoint, (A_hasDeriv κ x hf hf₁).deriv, A, (hf x).deriv]
  have h : (W κ x : ℂ) ^ 2 - (W' κ x : ℂ) = (V κ x : ℂ) := by
    exact_mod_cast riccati_kink κ x
  linear_combination h * f x

theorem factor_free {f f₁ : ℝ → ℂ} {f₂ : ℂ} (κ x : ℝ)
    (hf : ∀ y, HasDerivAt f (f₁ y) y) (hf₁ : HasDerivAt f₁ f₂ x) :
    A κ (Adjoint κ f) x = -f₂ + (κ : ℂ) ^ 2 * f x := by
  rw [A, (Adjoint_hasDeriv κ x hf hf₁).deriv, Adjoint, (hf x).deriv]
  have h : (W κ x : ℂ) ^ 2 + (W' κ x : ℂ) = (κ : ℂ) ^ 2 := by
    exact_mod_cast riccati_free κ x
  linear_combination h * f x

noncomputable def plane (k x : ℝ) : ℂ := YMEP.WindingSpectrum.wave k (x : ℂ)
noncomputable def jost (κ k x : ℝ) : ℂ :=
  ((W κ x : ℂ) - Complex.I * (k : ℂ)) * plane k x
noncomputable def jostSlope (κ k x : ℝ) : ℂ :=
  ((W' κ x : ℂ) + (k : ℂ) ^ 2 + Complex.I * (k : ℂ) * (W κ x : ℂ)) * plane k x

theorem plane_hasDeriv (k x : ℝ) :
    HasDerivAt (plane k) (Complex.I * (k : ℂ) * plane k x) x :=
  (YMEP.WindingSpectrum.wave_hasDerivAt k (x : ℂ)).comp_ofReal

theorem jost_from_plane (κ k x : ℝ) : Adjoint κ (plane k) x = jost κ k x := by
  rw [Adjoint, (plane_hasDeriv k x).deriv, jost]
  ring

theorem jost_hasDeriv (κ k x : ℝ) : HasDerivAt (jost κ k) (jostSlope κ k x) x := by
  have h := ((W_hasDeriv κ x).ofReal_comp.sub_const (Complex.I * (k : ℂ))).mul
    (plane_hasDeriv k x)
  change HasDerivAt (jost κ k) _ x at h
  apply h.congr_deriv
  dsimp only [jostSlope]
  ring_nf
  simp [Complex.I_sq]

theorem W'_hasDeriv (κ x : ℝ) :
    HasDerivAt (W' κ) (-2 * W κ x * W' κ x) x := by
  convert ((((YMEP.FK.sech_hasDerivAt (κ * x)).comp x
    ((hasDerivAt_id x).const_mul κ)).pow 2).const_mul (κ ^ 2)) using 1 <;>
    first | (funext y; dsimp [W, W']) | (dsimp [W, W']; ring)

theorem jostSlope_hasDeriv (κ k x : ℝ) : HasDerivAt (jostSlope κ k)
    (((-2 * W κ x * W' κ x : ℝ) : ℂ) * plane k x +
      Complex.I * (k : ℂ) * (W' κ x : ℂ) * plane k x +
      ((W' κ x : ℂ) + (k : ℂ) ^ 2 + Complex.I * (k : ℂ) * (W κ x : ℂ)) *
        (Complex.I * (k : ℂ) * plane k x)) x := by
  have h := (((W'_hasDeriv κ x).ofReal_comp.add_const ((k : ℂ) ^ 2)).add
    ((W_hasDeriv κ x).ofReal_comp.const_mul (Complex.I * (k : ℂ)))).mul
    (plane_hasDeriv k x)
  change HasDerivAt (jostSlope κ k) _ x at h
  apply h.congr_deriv
  dsimp only [Pi.add_apply, Pi.mul_apply]
  ring

theorem jost_eigenvalue (κ k x : ℝ) :
    -deriv (jostSlope κ k) x + (V κ x : ℂ) * jost κ k x =
      ((k : ℂ) ^ 2 + (κ : ℂ) ^ 2) * jost κ k x := by
  rw [(jostSlope_hasDeriv κ k x).deriv]
  have h : (V κ x : ℂ) = (κ : ℂ) ^ 2 - 2 * (W' κ x : ℂ) := by
    rw [potential_eq]; dsimp [W']; push_cast; ring
  rw [h]
  dsimp [jost]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem jost_inverse (κ k x : ℝ) :
    A κ (jost κ k) x = ((k : ℂ) ^ 2 + (κ : ℂ) ^ 2) * plane k x := by
  rw [A, (jost_hasDeriv κ k x).deriv]
  have h : (W κ x : ℂ) ^ 2 + (W' κ x : ℂ) = (κ : ℂ) ^ 2 := by
    exact_mod_cast riccati_free κ x
  dsimp [jost, jostSlope]
  linear_combination h * plane k x

/-- The exceptional translation mode is retained explicitly. -/
theorem zero_mode (κ x : ℝ) :
    deriv (fun y => YMEP.FK.sech (κ * y)) x +
      W κ x * YMEP.FK.sech (κ * x) = 0 := by
  have hd := (YMEP.FK.sech_hasDerivAt (κ * x)).comp x
    ((hasDerivAt_id x).const_mul κ)
  change HasDerivAt (fun y => YMEP.FK.sech (κ * y)) _ x at hd
  rw [hd.deriv]
  dsimp [W]
  ring

noncomputable def envelope (κ k x : ℝ) : ℂ := (W κ x : ℂ) - Complex.I * (k : ℂ)
noncomputable def incoming (κ k : ℝ) : ℂ := -(κ : ℂ) - Complex.I * (k : ℂ)
noncomputable def outgoing (κ k : ℝ) : ℂ := (κ : ℂ) - Complex.I * (k : ℂ)
noncomputable def transmission (κ k : ℝ) : ℂ := outgoing κ k / incoming κ k

theorem envelope_atTop {κ : ℝ} (hκ : 0 < κ) (k : ℝ) :
    Tendsto (envelope κ k) atTop (𝓝 (outgoing κ k)) := by
  have ht := YMEP.FK.tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hκ)
  convert ((Complex.continuous_ofReal.tendsto (κ * 1)).comp
    (ht.const_mul κ)).sub_const (Complex.I * (k : ℂ)) using 1
  · funext y; simp only [envelope, W, Function.comp_apply, id_eq]
  · simp only [outgoing, mul_one]

theorem envelope_atBot {κ : ℝ} (hκ : 0 < κ) (k : ℝ) :
    Tendsto (envelope κ k) atBot (𝓝 (incoming κ k)) := by
  have ht := YMEP.FK.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hκ)
  convert ((Complex.continuous_ofReal.tendsto (κ * (-1))).comp
    (ht.const_mul κ)).sub_const (Complex.I * (k : ℂ)) using 1
  · funext y; simp only [envelope, W, Function.comp_apply, id_eq]
  · simp only [incoming, mul_neg_one, Complex.ofReal_neg]

/-- Direction matters: the inverse transmission is EP's Cayley connection. -/
theorem inverse_transmission (κ k : ℝ) :
    (transmission κ k)⁻¹ = YMEP.BoundaryPhase.cayley κ k := by
  rw [transmission, inv_div]
  unfold incoming outgoing YMEP.BoundaryPhase.cayley
  have h₁ : -(κ : ℂ) - Complex.I * (k : ℂ) =
      -Complex.I * ((k : ℂ) - Complex.I * (κ : ℂ)) := by ring_nf; simp [Complex.I_sq]
  have h₂ : (κ : ℂ) - Complex.I * (k : ℂ) =
      -Complex.I * ((k : ℂ) + Complex.I * (κ : ℂ)) := by ring_nf; simp [Complex.I_sq]
  rw [h₁, h₂, mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]

theorem inverse_transmission_phase {k : ℝ} (hk : 0 < k) (κ : ℝ) :
    (transmission κ k)⁻¹ =
      Complex.exp (Complex.I * ((-2 * arctan (κ / k) : ℝ) : ℂ)) := by
  rw [inverse_transmission, YMEP.BoundaryPhase.cayley_eq_exp hk]

theorem inverse_transmission_unitary {κ k : ℝ} (h : k ≠ 0 ∨ κ ≠ 0) :
    star ((transmission κ k)⁻¹) * (transmission κ k)⁻¹ = 1 := by
  rw [inverse_transmission]
  exact YMEP.BoundaryPhase.cayley_unitary h

/-! The action comparison carries the exact endpoint contribution. -/

theorem action_density (κ x u v : ℝ) :
    (v + W κ x * u) ^ 2 = v ^ 2 + V κ x * u ^ 2 +
      (W' κ x * u ^ 2 + 2 * W κ x * u * v) := by
  rw [← riccati_kink]
  ring

theorem action_boundary {u v : ℝ → ℝ} (κ a b : ℝ)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) :
    (∫ x in a..b, (v x + W κ x * u x) ^ 2) =
      (∫ x in a..b, (v x) ^ 2 + V κ x * (u x) ^ 2) +
      (W κ b * (u b) ^ 2 - W κ a * (u a) ^ 2) := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hW : Continuous (W κ) := continuous_iff_continuousAt.mpr fun x => (W_hasDeriv κ x).continuousAt
  have hWp : Continuous (W' κ) := continuous_iff_continuousAt.mpr fun x => (W'_hasDeriv κ x).continuousAt
  have hV : Continuous (V κ) := by
    have he : V κ = fun x => W κ x ^ 2 - W' κ x := by funext x; exact (riccati_kink κ x).symm
    rw [he]; fun_prop
  have hbase : Continuous (fun x => (v x) ^ 2 + V κ x * (u x) ^ 2) := by fun_prop
  have hcross : Continuous (fun x => W' κ x * (u x) ^ 2 + 2 * W κ x * u x * v x) := by fun_prop
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => W κ y * (u y) ^ 2)
      (W' κ x * (u x) ^ 2 + 2 * W κ x * u x * v x) x := by
    intro x _
    convert (W_hasDeriv κ x).mul ((hu x).pow 2) using 1; simp only [Pi.pow_apply]; ring
  simp_rw [action_density]
  rw [intervalIntegral.integral_add (hbase.intervalIntegrable a b) (hcross.intervalIntegrable a b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcross.intervalIntegrable a b)]

end YMEP.KinkDarboux
