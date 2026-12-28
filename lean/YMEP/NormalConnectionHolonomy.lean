import YMEP.KinkZeroMode
import YMEP.WindingSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Holonomy of the geometrically derived variable normal connection

RSSET source: Mitchell, quant-ph/0001059, section II after eq. (4),
https://arxiv.org/html/quant-ph/0001059 ; Barrett–Kerr–Louko, 1211.4557,
Appendix B (already used in WindingSpectrum).
Cargo: one-dimensional parallel transport, gauge transformation and shifted
circle spectrum. The actual continuous local connection remains an input
computed from the moving normal frame, not a prescribed constant slip.
Length, its integral, orientation and conversion to radians are retained.
The parallel-transport multiplier and the spectral boundary multiplier
are inverse phases; that sign is proved rather than conflated.
-/

namespace YMEP.NormalConnectionHolonomy

open Real MeasureTheory

noncomputable def primitive (ω : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, ω t
noncomputable def shift (ω : ℝ → ℝ) (L : ℝ) : ℝ := primitive ω L / (2 * π)
noncomputable def mode (ω : ℝ → ℝ) (k s : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k * s - primitive ω s : ℝ) : ℂ))
noncomputable def covariantOperator (ω : ℝ → ℝ) (z : ℝ → ℂ) (s : ℝ) : ℂ :=
  -Complex.I * deriv z s + (ω s : ℂ) * z s
noncomputable def averageGauge (ω : ℝ → ℝ) (L s : ℝ) : ℝ :=
  primitive ω L / L * s - primitive ω s
noncomputable def spectralIndex (ω : ℝ → ℝ) (L : ℝ) (N : ℤ) : ℝ :=
  (2 * π * (N : ℝ) + primitive ω L) / L

@[simp] theorem primitive_zero (ω : ℝ → ℝ) : primitive ω 0 = 0 := by
  simp [primitive]

theorem primitive_hasDeriv (ω : ℝ → ℝ) (hω : Continuous ω) (s : ℝ) :
    HasDerivAt (primitive ω) (ω s) s := by
  exact intervalIntegral.integral_hasDerivAt_right (hω.intervalIntegrable 0 s)
    hω.aestronglyMeasurable.stronglyMeasurableAtFilter hω.continuousAt

theorem mode_hasDeriv (ω : ℝ → ℝ) (hω : Continuous ω) (k s : ℝ) :
    HasDerivAt (mode ω k) (Complex.I * ((k - ω s : ℝ) : ℂ) * mode ω k s) s := by
  have h := (((((hasDerivAt_id s).const_mul k).sub
    (primitive_hasDeriv ω hω s)).ofReal_comp.const_mul Complex.I).cexp)
  change HasDerivAt (mode ω k) _ s at h
  exact h.congr_deriv (by dsimp [mode]; ring_nf)

theorem mode_norm (ω : ℝ → ℝ) (k s : ℝ) : ‖mode ω k s‖ = 1 := by
  unfold mode
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem mode_equation (ω : ℝ → ℝ) (hω : Continuous ω) (k s : ℝ) :
    covariantOperator ω (mode ω k) s = (k : ℂ) * mode ω k s := by
  unfold covariantOperator
  rw [(mode_hasDeriv ω hω k s).deriv]
  push_cast
  ring_nf
  simp

noncomputable def gaugeFactor (θ : ℝ) : ℂ := Complex.exp (-Complex.I * (θ : ℂ))

theorem gaugeFactor_norm (θ : ℝ) : ‖gaugeFactor θ‖ = 1 := by
  have he : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold gaugeFactor
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The coefficient transforms inversely to the rotating real frame. -/
theorem gauge_section_hasDeriv {θ : ℝ → ℝ} {z : ℝ → ℂ} {w s : ℝ} {dz : ℂ}
    (hθ : HasDerivAt θ w s) (hz : HasDerivAt z dz s) :
    HasDerivAt (fun x => gaugeFactor (θ x) * z x)
      (gaugeFactor (θ s) * (dz - Complex.I * (w : ℂ) * z s)) s := by
  have h := YMEP.KinkZeroMode.rotating_frame_derivative hθ.neg hz
  have he : (fun x => Complex.exp (Complex.I * ((-θ x : ℝ) : ℂ)) * z x) =
      (fun x => gaugeFactor (θ x) * z x) := by
    funext x
    unfold gaugeFactor
    push_cast
    ring_nf
  simp only [Pi.neg_apply] at h
  rw [he] at h
  exact h.congr_deriv (by dsimp [gaugeFactor]; push_cast; ring_nf)

theorem gauge_operator_algebra (θ w ω : ℝ) (z dz : ℂ) :
    -Complex.I * (gaugeFactor θ * (dz - Complex.I * (w : ℂ) * z)) +
      ((ω + w : ℝ) : ℂ) * (gaugeFactor θ * z) =
        gaugeFactor θ * (-Complex.I * dz + (ω : ℂ) * z) := by
  push_cast
  ring_nf
  simp

theorem gauge_kinetic_invariant (θ w ω : ℝ) (z dz : ℂ) :
    ‖-Complex.I * (gaugeFactor θ * (dz - Complex.I * (w : ℂ) * z)) +
      ((ω + w : ℝ) : ℂ) * (gaugeFactor θ * z)‖ ^ 2 =
        ‖-Complex.I * dz + (ω : ℂ) * z‖ ^ 2 := by
  rw [gauge_operator_algebra, norm_mul, gaugeFactor_norm, one_mul]

@[simp] theorem mode_at_zero (ω : ℝ → ℝ) (k : ℝ) : mode ω k 0 = 1 := by
  simp [mode]

/-- Periodicity at the circle endpoints forces the full holonomy-shifted
spectrum, even though the connection varies around the circle. -/
theorem boundary_iff (ω : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (k : ℝ) :
    mode ω k L = mode ω k 0 ↔ ∃ N : ℤ, k = spectralIndex ω L N := by
  rw [mode_at_zero]
  unfold mode
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hi := congrArg Complex.im hN
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, one_mul, zero_mul, add_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, mul_zero,
      sub_zero] at hi
    norm_num at hi
    unfold spectralIndex
    apply (eq_div_iff hL).mpr
    nlinarith [hi]
  · rintro ⟨N, rfl⟩
    refine ⟨N, ?_⟩
    have he : spectralIndex ω L N * L - primitive ω L = 2 * π * (N : ℝ) := by
      unfold spectralIndex
      field_simp
      ring
    rw [he]
    push_cast
    ring

theorem quantized_mode_periodic (ω : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (N : ℤ) :
    mode ω (spectralIndex ω L N) L = mode ω (spectralIndex ω L N) 0 :=
  (boundary_iff ω hL _).mpr ⟨N, rfl⟩

noncomputable def integratingFactor (ω : ℝ → ℝ) (k s : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((k * s - primitive ω s : ℝ) : ℂ)))

theorem integratingFactor_hasDeriv (ω : ℝ → ℝ) (hω : Continuous ω) (k s : ℝ) :
    HasDerivAt (integratingFactor ω k)
      (-Complex.I * ((k - ω s : ℝ) : ℂ) * integratingFactor ω k s) s := by
  have h := (((((hasDerivAt_id s).const_mul k).fun_sub
    (primitive_hasDeriv ω hω s)).ofReal_comp.const_mul Complex.I).neg.cexp)
  change HasDerivAt (integratingFactor ω k) _ s at h
  exact h.congr_deriv (by dsimp [integratingFactor]; ring_nf)

theorem factor_mode_inverse (ω : ℝ → ℝ) (k s : ℝ) :
    integratingFactor ω k s * mode ω k s = 1 := by
  unfold integratingFactor mode
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Every differentiable eigenfield is in the constructed mode family. -/
theorem eigenfield_solution (ω : ℝ → ℝ) (hω : Continuous ω) (k : ℝ) (z : ℝ → ℂ)
    (hz : Differentiable ℝ z)
    (heigen : ∀ s, covariantOperator ω z s = (k : ℂ) * z s) (s : ℝ) :
    z s = z 0 * mode ω k s := by
  have hzero : ∀ x, HasDerivAt (fun y => z y * integratingFactor ω k y) 0 x := by
    intro x
    have he := heigen x
    unfold covariantOperator at he
    have hdz : deriv z x - Complex.I * ((k - ω x : ℝ) : ℂ) * z x = 0 := by
      calc
        deriv z x - Complex.I * ((k - ω x : ℝ) : ℂ) * z x =
            Complex.I * (-Complex.I * deriv z x + (ω x : ℂ) * z x - (k : ℂ) * z x) := by
          push_cast
          ring_nf
          simp
        _ = 0 := by rw [he, sub_self, mul_zero]
    apply ((hz x).hasDerivAt.mul (integratingFactor_hasDeriv ω hω k x)).congr_deriv
    calc
      _ = integratingFactor ω k x *
          (deriv z x - Complex.I * ((k - ω x : ℝ) : ℂ) * z x) := by ring
      _ = 0 := by rw [hdz, mul_zero]
  have hconst := is_const_of_deriv_eq_zero (fun x => (hzero x).differentiableAt)
    (fun x => (hzero x).deriv)
  have hp : z s * integratingFactor ω k s = z 0 := by
    simpa [integratingFactor] using hconst s 0
  calc z s = z s * (integratingFactor ω k s * mode ω k s) := by rw [factor_mode_inverse, mul_one]
       _ = (z s * integratingFactor ω k s) * mode ω k s := by ring
       _ = z 0 * mode ω k s := by rw [hp]

theorem eigenfield_spectrum (ω : ℝ → ℝ) (hω : Continuous ω) {L : ℝ} (hL : L ≠ 0)
    (k : ℝ) (z : ℝ → ℂ) (hz : Differentiable ℝ z)
    (heigen : ∀ s, covariantOperator ω z s = (k : ℂ) * z s)
    (hnonzero : z 0 ≠ 0) (hperiod : z L = z 0) :
    ∃ N : ℤ, k = spectralIndex ω L N := by
  apply (boundary_iff ω hL k).mp
  rw [mode_at_zero]
  apply mul_left_cancel₀ hnonzero
  rw [mul_one]
  rw [← eigenfield_solution ω hω k z hz heigen L, hperiod]

theorem dimensionless_index (ω : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (N : ℤ) :
    L / (2 * π) * spectralIndex ω L N = (N : ℝ) + shift ω L := by
  unfold spectralIndex shift
  field_simp

/-- The local circle length cancels only after the operator is rescaled. -/
theorem normalized_mode_equation (ω : ℝ → ℝ) (hω : Continuous ω)
    {L : ℝ} (hL : L ≠ 0) (N : ℤ) (s : ℝ) :
    ((L / (2 * π) : ℝ) : ℂ) *
      covariantOperator ω (mode ω (spectralIndex ω L N)) s =
        (((N : ℝ) + shift ω L : ℝ) : ℂ) * mode ω (spectralIndex ω L N) s := by
  rw [mode_equation ω hω, ← mul_assoc, ← Complex.ofReal_mul, dimensionless_index ω hL]

@[simp] theorem averageGauge_zero (ω : ℝ → ℝ) (L : ℝ) : averageGauge ω L 0 = 0 := by
  simp [averageGauge]

theorem averageGauge_endpoint (ω : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) :
    averageGauge ω L L = 0 := by
  unfold averageGauge
  rw [div_mul_cancel₀ _ hL, sub_self]

theorem averageGauge_hasDeriv (ω : ℝ → ℝ) (hω : Continuous ω) (L s : ℝ) :
    HasDerivAt (averageGauge ω L) (primitive ω L / L - ω s) s := by
  unfold averageGauge
  convert ((hasDerivAt_id s).const_mul (primitive ω L / L)).fun_sub
    (primitive_hasDeriv ω hω s) using 1 <;> first | rfl | ring

/-- The frame gauge changes the variable coefficient to its derived mean. -/
theorem average_connection (ω : ℝ → ℝ) (L s : ℝ) :
    ω s + (primitive ω L / L - ω s) = primitive ω L / L := by ring

/-- Removing the connection moves its information to the endpoint phase. -/
theorem ungauged_mode (ω : ℝ → ℝ) (k s : ℝ) :
    Complex.exp (Complex.I * (primitive ω s : ℂ)) * mode ω k s =
      Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) := by
  unfold mode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def parallelPhase (ω : ℝ → ℝ) (L : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (primitive ω L : ℂ))

/-- The parallel multiplier is inverse to the positive spectral boundary
phase used in WindingSpectrum. -/
theorem parallel_spectral_inverse (ω : ℝ → ℝ) (L : ℝ) :
    parallelPhase ω L * YMEP.WindingSpectrum.phase (shift ω L) = 1 := by
  unfold parallelPhase YMEP.WindingSpectrum.phase shift
  rw [← Complex.exp_add]
  have he : -Complex.I * (primitive ω L : ℂ) +
      ((2 * π * (primitive ω L / (2 * π)) : ℝ) : ℂ) * Complex.I = 0 := by
    have hp : π ≠ 0 := pi_ne_zero
    push_cast
    field_simp
    ring
  rw [he, Complex.exp_zero]

/-- Gauge changes retain the actual boundary increment, including winding. -/
theorem primitive_gauge (ω θ dθ : ℝ → ℝ) (hω : Continuous ω) (hdθ : Continuous dθ)
    (hθ : ∀ s, HasDerivAt θ (dθ s) s) (L : ℝ) :
    primitive (fun s => ω s + dθ s) L = primitive ω L + θ L - θ 0 := by
  unfold primitive
  rw [intervalIntegral.integral_add (hω.intervalIntegrable 0 L) (hdθ.intervalIntegrable 0 L)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hθ s) (hdθ.intervalIntegrable 0 L)]
  ring

theorem shift_gauge_winding (ω θ dθ : ℝ → ℝ) (hω : Continuous ω) (hdθ : Continuous dθ)
    (hθ : ∀ s, HasDerivAt θ (dθ s) s) (L : ℝ) (m : ℤ)
    (hend : θ L - θ 0 = 2 * π * (m : ℝ)) :
    shift (fun s => ω s + dθ s) L = shift ω L + (m : ℝ) := by
  unfold shift
  rw [primitive_gauge ω θ dθ hω hdθ hθ L]
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  nlinarith [hend]

/-- A periodic change of normal frame preserves the spectral holonomy. -/
theorem spectral_phase_gauge (ω θ dθ : ℝ → ℝ) (hω : Continuous ω) (hdθ : Continuous dθ)
    (hθ : ∀ s, HasDerivAt θ (dθ s) s) (L : ℝ) (m : ℤ)
    (hend : θ L - θ 0 = 2 * π * (m : ℝ)) :
    YMEP.WindingSpectrum.phase (shift (fun s => ω s + dθ s) L) =
      YMEP.WindingSpectrum.phase (shift ω L) := by
  apply (YMEP.WindingSpectrum.phase_eq_iff _ _).mpr
  refine ⟨m, ?_⟩
  rw [shift_gauge_winding ω θ dθ hω hdθ hθ L m hend]
  ring

end YMEP.NormalConnectionHolonomy
