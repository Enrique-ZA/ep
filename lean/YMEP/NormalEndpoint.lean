import YMEP.KinkModuli

/-!
# Charged endpoints of the actual kink normal orientation

RSSET: Makeenko, arXiv:0906.4487, charged endpoints and parallel transport
(36)--(39). Only this operator structure is transferred. The field is the
existing KinkModuli.wallNormal, its positive finite-width radial factor,
and the already derived normal connection, with its existing gauge sign.
The base is the extra longitudinal strand coordinate of KinkModuli.
No internal family-circle identification, Gaussian integration measure,
source response coefficient or microscopic connection is asserted here.
-/

namespace YMEP.NormalEndpoint

open Real MeasureTheory

noncomputable def phase (χ : ℝ) : ℂ := Complex.exp ((χ : ℂ) * Complex.I)

theorem phase_norm (χ : ℝ) : ‖phase χ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I χ

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  push_cast
  rw [add_mul, Complex.exp_add]

theorem radial_positive (g X x : ℝ) : 0 < YMEP.KinkModuli.radial g X x := by
  unfold YMEP.KinkModuli.radial YMEP.FK.sech
  positivity

/-- The complex field is taken from the two components of the existing
normal profile at every finite transverse point. -/
theorem wall_complex (g X χ x : ℝ) :
    ((YMEP.KinkModuli.wallNormal g X χ x 0 : ℝ) : ℂ) +
      Complex.I * ((YMEP.KinkModuli.wallNormal g X χ x 1 : ℝ) : ℂ) =
        (YMEP.KinkModuli.radial g X x : ℂ) * phase χ := by
  rw [phase, Complex.exp_ofReal_mul_I]
  simp [YMEP.KinkModuli.wallNormal]
  ring

/-- Normalizing the actual transverse component recovers its unit charged
orientation without a core-localization approximation. -/
theorem wall_unit_phase (g X χ x : ℝ) :
    (((YMEP.KinkModuli.wallNormal g X χ x 0 : ℝ) : ℂ) +
      Complex.I * ((YMEP.KinkModuli.wallNormal g X χ x 1 : ℝ) : ℂ)) /
        (YMEP.KinkModuli.radial g X x : ℂ) = phase χ := by
  rw [wall_complex]
  have hr : (YMEP.KinkModuli.radial g X x : ℂ) ≠ 0 := by
    exact_mod_cast (radial_positive g X x).ne'
  exact mul_div_cancel_left₀ _ hr

/-- Unit charge is read from the actual normal-frame transformation. -/
theorem phase_frame_change (χ θ : ℝ) :
    phase (χ - θ) = YMEP.NormalConnectionHolonomy.gaugeFactor θ * phase χ := by
  unfold phase YMEP.NormalConnectionHolonomy.gaugeFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def angle (χa χb A : ℝ) : ℝ := χa - χb - A
noncomputable def link (χa χb A : ℝ) : ℂ := phase (angle χa χb A)

theorem link_endpoints (χa χb A : ℝ) :
    link χa χb A = phase (-χb) * phase (-A) * phase χa := by
  calc
    link χa χb A = phase ((-χb + -A) + χa) := by
      unfold link angle
      congr 1
      ring
    _ = phase (-χb + -A) * phase χa := phase_add _ _
    _ = phase (-χb) * phase (-A) * phase χa := by rw [phase_add (-χb) (-A)]

theorem link_norm (χa χb A : ℝ) : ‖link χa χb A‖ = 1 := phase_norm _

theorem angle_frame_change (χa χb A θa θb : ℝ) :
    angle (χa - θa) (χb - θb) (A + θb - θa) = angle χa χb A := by
  unfold angle
  ring

theorem link_frame_change (χa χb A θa θb : ℝ) :
    link (χa - θa) (χb - θb) (A + θb - θa) = link χa χb A := by
  unfold link
  rw [angle_frame_change]

theorem link_concat (χa χb χc A B : ℝ) :
    link χa χb A * link χb χc B = link χa χc (A + B) := by
  rw [link, link, ← phase_add]
  change phase _ = phase _
  congr 1
  unfold angle
  ring

noncomputable def strandAngle (χ ω : ℝ → ℝ) (a b : ℝ) : ℝ :=
  angle (χ a) (χ b) (∫ s in a..b, ω s)

noncomputable def strandLink (χ ω : ℝ → ℝ) (a b : ℝ) : ℂ :=
  phase (strandAngle χ ω a b)

theorem strand_angle_velocity (χ dχ ω : ℝ → ℝ)
    (hχ : ∀ s, HasDerivAt χ (dχ s) s) (hdχ : Continuous dχ) (hω : Continuous ω)
    (a b : ℝ) :
    strandAngle χ ω a b = -(∫ s in a..b, dχ s + ω s) := by
  rw [intervalIntegral.integral_add (hdχ.intervalIntegrable a b) (hω.intervalIntegrable a b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hχ s)
      (hdχ.intervalIntegrable a b)]
  unfold strandAngle angle
  ring

/-- A real frame change on the actual interval changes the connection by
the endpoint difference. Periodicity is unnecessary for this open link. -/
theorem strand_link_frame_change (χ ω θ dθ : ℝ → ℝ)
    (hω : Continuous ω) (hdθ : Continuous dθ)
    (hθ : ∀ s, HasDerivAt θ (dθ s) s) (a b : ℝ) :
    strandLink (fun s => χ s - θ s) (fun s => ω s + dθ s) a b =
      strandLink χ ω a b := by
  have hi : (∫ s in a..b, ω s + dθ s) = (∫ s in a..b, ω s) + θ b - θ a := by
    rw [intervalIntegral.integral_add (hω.intervalIntegrable a b) (hdθ.intervalIntegrable a b),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hθ s)
        (hdθ.intervalIntegrable a b)]
    ring
  unfold strandLink strandAngle
  rw [hi, angle_frame_change]

theorem strand_link_concat (χ ω : ℝ → ℝ) (hω : Continuous ω) (a b c : ℝ) :
    strandLink χ ω a b * strandLink χ ω b c = strandLink χ ω a c := by
  change link (χ a) (χ b) _ * link (χ b) (χ c) _ = link (χ a) (χ c) _
  rw [link_concat, intervalIntegral.integral_add_adjacent_intervals
    (hω.intervalIntegrable a b) (hω.intervalIntegrable b c)]

/-- The same covariant velocity that occurs in the endpoint angle has the
finite-width kinetic coefficient already derived from the original model. -/
theorem endpoint_kinetic_coefficient {g : ℝ} (hg : 0 < g) (X χ dχ ω : ℝ) :
    (∫ x : ℝ, YMEP.KinkModuli.kineticDensity g X χ 0 dχ ω x) =
      4 * g * sqrt g * (dχ + ω) ^ 2 := by
  rw [YMEP.KinkModuli.integrated_kinetic hg]
  simp [YMEP.KinkModuli.reducedKinetic]

/-- The lift of the actual varying-connection eigenmode. -/
noncomputable def modeAngle (ω : ℝ → ℝ) (k s : ℝ) : ℝ :=
  k * s - YMEP.NormalConnectionHolonomy.primitive ω s

theorem mode_phase (ω : ℝ → ℝ) (k s : ℝ) :
    phase (modeAngle ω k s) = YMEP.NormalConnectionHolonomy.mode ω k s := by
  unfold phase modeAngle YMEP.NormalConnectionHolonomy.mode
  congr 1
  ring

theorem mode_angle_hasDeriv (ω : ℝ → ℝ) (hω : Continuous ω) (k s : ℝ) :
    HasDerivAt (modeAngle ω k) (k - ω s) s := by
  have hl : HasDerivAt (fun t : ℝ => k * t) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  exact hl.fun_sub (YMEP.NormalConnectionHolonomy.primitive_hasDeriv ω hω s)

/-- No clock or family-step normalization is removed from this angle. -/
theorem mode_strand_angle (ω : ℝ → ℝ) (hω : Continuous ω) (k a b : ℝ) :
    strandAngle (modeAngle ω k) ω a b = -k * (b - a) := by
  rw [strand_angle_velocity (modeAngle ω k) (fun s => k - ω s) ω
    (mode_angle_hasDeriv ω hω k) (continuous_const.sub hω) hω]
  simp only [sub_add_cancel, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem mode_strand_link (ω : ℝ → ℝ) (hω : Continuous ω) (k a b : ℝ) :
    strandLink (modeAngle ω k) ω a b = phase (-k * (b - a)) := by
  unfold strandLink
  rw [mode_strand_angle ω hω]

end YMEP.NormalEndpoint
