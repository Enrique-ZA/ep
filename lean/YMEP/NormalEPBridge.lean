import YMEP.NormalDiskEnergy
import YMEP.StrandEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Framed quantum boundary mode and the EP spectrum

This instantiates the framing-phase extension action using EP's existing phase functions.
It is a realization of the mass prescription by a specified kinetic action, not
an assertion that the longitudinal pinned-chain action is that normal action.
The separately verified common nonlinear completion and exact strand
unit-sector restriction are in CovariantSigmaBridge.lean; WeightedFraming.lean
retains the target metric in its boundary minimization. Their physical
normal-geometry and admissibility hypotheses are stated explicitly.
Source for the boundary response: https://arxiv.org/html/2201.11100, B.4.
-/

namespace YMEP.NormalEP

open Complex Real

noncomputable def mode (N : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * YMEP.WindingSpectrum.wave (N : ℝ) z

noncomputable def covariantMode (N : ℤ) (a δ : ℝ) (z : ℂ) : ℂ :=
  -Complex.I * deriv (mode N a) z + (δ : ℂ) * mode N a z

theorem mode_hasDeriv (N : ℤ) (a : ℝ) (z : ℂ) :
    HasDerivAt (mode N a) (Complex.I * (N : ℂ) * mode N a z) z := by
  change HasDerivAt (fun w => (a : ℂ) * YMEP.WindingSpectrum.wave (N : ℝ) w) _ z
  convert (YMEP.WindingSpectrum.wave_hasDerivAt (N : ℝ) z).const_mul (a : ℂ) using 1; 
    simp [mode]; ring

theorem covariant_eigenvalue (N : ℤ) (a δ : ℝ) (z : ℂ) :
    covariantMode N a δ z = (((N : ℝ) + δ : ℝ) : ℂ) * mode N a z := by
  unfold covariantMode
  rw [(mode_hasDeriv N a z).deriv]
  push_cast
  ring_nf
  simp

theorem wave_norm_real (q θ : ℝ) : ‖YMEP.WindingSpectrum.wave q (θ : ℂ)‖ = 1 := by
  unfold YMEP.WindingSpectrum.wave
  have he : Complex.I * (q : ℂ) * (θ : ℂ) = ((q * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I _

theorem mode_norm_sq (N : ℤ) (a θ : ℝ) : ‖mode N a (θ : ℂ)‖ ^ 2 = a ^ 2 := by
  rw [mode, norm_mul, wave_norm_real, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Weighted framing is computed from the quantum current, not imposed as a separate helicity. -/
theorem current_density (N : ℤ) (a δ θ : ℝ) :
    (star (mode N a (θ : ℂ)) * covariantMode N a δ (θ : ℂ)).re =
      ((N : ℝ) + δ) * a ^ 2 := by
  rw [covariant_eigenvalue]
  have he : star (mode N a (θ : ℂ)) *
      ((((N : ℝ) + δ : ℝ) : ℂ) * mode N a (θ : ℂ)) =
      (((N : ℝ) + δ : ℝ) : ℂ) * (star (mode N a (θ : ℂ)) * mode N a (θ : ℂ)) := by ring
  rw [he]
  change (((((N : ℝ) + δ : ℝ) : ℂ) *
    (star (mode N a (θ : ℂ)) * mode N a (θ : ℂ)))).re = _
  simp only [Complex.star_def]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, mode_norm_sq]

/-- Averaging the boundary current keeps integer linking and connection shift separate. -/
theorem averaged_current (N : ℤ) (a δ : ℝ) :
    (1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π,
      (star (mode N a (θ : ℂ)) * covariantMode N a δ (θ : ℂ)).re) =
      ((N : ℝ) + δ) * a ^ 2 := by
  simp_rw [current_density]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have hp : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- All existing non-breather phase branches are evaluated in the same normal kinetic action. -/
theorem normal_mass_eq_model (m₀ : ℝ) (N : ℕ) (rep : YMEP.StrandEq.Rep) :
    m₀ * YMEP.NormalDisk.energy
      ((N : ℝ) + YMEP.StrandEq.deltaSlipV false N rep)
      (YMEP.NormalDisk.extension ((N : ℝ) + YMEP.StrandEq.deltaSlipV false N rep) 1)
      (YMEP.NormalDisk.slope ((N : ℝ) + YMEP.StrandEq.deltaSlipV false N rep) 1) =
    YMEP.StrandEq.massV m₀ false N rep := by
  rw [YMEP.NormalDisk.minimum_energy]
  simp [YMEP.StrandEq.massV]

/-- The actual pinned branch derives its binding shift by minimizing before subtraction. -/
theorem up_binding (m₀ : ℝ) :
    m₀ * (YMEP.NormalDisk.energy (5 + YMEP.StrandEq.deltaPNv 5)
      (YMEP.NormalDisk.extension (5 + YMEP.StrandEq.deltaPNv 5) 1)
      (YMEP.NormalDisk.slope (5 + YMEP.StrandEq.deltaPNv 5) 1) -
      YMEP.NormalDisk.energy 5 (YMEP.NormalDisk.extension 5 1) (YMEP.NormalDisk.slope 5 1)) =
      m₀ * (|5 + YMEP.StrandEq.deltaPNv 5| - 5) := by
  rw [YMEP.NormalDisk.minimum_shift]
  norm_num

end YMEP.NormalEP
