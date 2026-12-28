import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic
import YMEP.StrandEquation
import YMEP.StrandMass
import YMEP.PhaseSlip
import YMEP.SlipTerms
import YMEP.AlphaParams
import YMEP.CrystalDerivations
import YMEP.NormalDiskEnergy
import YMEP.SubdivisionBoundary
import YMEP.BoundaryPhase

/-!
# 1D Localized Impurity Scattering, Friedel Oscillation, and the Extended Phase Slip

RSSET primary sources:
- Langreth, Phys. Rev. 150 (1966) 516 / Friedel (1952, 1958): Friedel sum rule
  connecting scattering phase shifts to localized charge and density oscillations.
- Kottos–Smilansky https://arxiv.org/abs/nlin/0207049: Transmission phase delay
  through localized vertices on 1D graphs.
- Calogero (1967): Variable phase approach converting boundary scattering
  into cumulative phase delay.

Dimensionless mathematical cargo:
- Localized barrier transmission amplitude `t = 2k / (2k + iν)` and reflection `r = -iν / (2k + iν)`.
- Unitarity: `normSq t + normSq r = 1`.
- Transmission phase shift: `arg(t) = -arctan(ν / (2k))`.
- Cumulative forward phase delay `N arctan(C / N)` and anchored vertex term `δ_vertex`.
- Standing-wave backscattering density interference `2 Re(r e^{-2i K_F x})` generating `δ_Friedel`.
- Invariant product `A_F K_F = (3√3 / 4) / R*` independent of tension `ξ`.
- Exact physical mass identity `m(N) = m₀ |N + δ_extended(N)|`.
-/

namespace YMEP.ExtendedPhaseSlip

open Complex
open Real

/-- Transmission amplitude through a localized 1D barrier with strength ν at wavenumber k. -/
noncomputable def transAmp (ν k : ℝ) : ℂ :=
  ((2 * k : ℝ) : ℂ) / (((2 * k : ℝ) : ℂ) + I * (ν : ℂ))

/-- Reflection amplitude from a localized 1D barrier. -/
noncomputable def reflAmp (ν k : ℝ) : ℂ :=
  (-I * (ν : ℂ)) / (((2 * k : ℝ) : ℂ) + I * (ν : ℂ))

/-- Unitarity / probability conservation: |t|² + |r|² = 1. -/
theorem scattering_unitarity {ν k : ℝ} (h : k ≠ 0 ∨ ν ≠ 0) :
    normSq (transAmp ν k) + normSq (reflAmp ν k) = 1 := by
  have hpos : 0 < (2 * k) ^ 2 + ν ^ 2 := by
    cases h with
    | inl hk => positivity
    | inr hν => positivity
  simp only [transAmp, reflAmp, normSq_div]
  have hden : normSq (((2 * k : ℝ) : ℂ) + I * (ν : ℂ)) = (2 * k) ^ 2 + ν ^ 2 := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  have ht : normSq (((2 * k : ℝ) : ℂ)) = (2 * k) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hr : normSq (-I * (ν : ℂ)) = ν ^ 2 := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [ht, hr, hden, ← add_div]
  have he : (2 * k) ^ 2 + ν ^ 2 ≠ 0 := hpos.ne'
  exact div_self he

/-- Real part of transmission amplitude. -/
theorem transAmp_re {ν k : ℝ} (h : k ≠ 0 ∨ ν ≠ 0) :
    (transAmp ν k).re = (4 * k ^ 2) / (4 * k ^ 2 + ν ^ 2) := by
  have hpos : 0 < (2 * k) ^ 2 + ν ^ 2 := by
    cases h with
    | inl hk => positivity
    | inr hν => positivity
  simp only [transAmp, div_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring_nf

/-- Imaginary part of transmission amplitude. -/
theorem transAmp_im {ν k : ℝ} (h : k ≠ 0 ∨ ν ≠ 0) :
    (transAmp ν k).im = -(2 * k * ν) / (4 * k ^ 2 + ν ^ 2) := by
  have hpos : 0 < (2 * k) ^ 2 + ν ^ 2 := by
    cases h with
    | inl hk => positivity
    | inr hR => positivity
  simp only [transAmp, div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring_nf

/-- The phase ratio im(t)/re(t) equals -ν/(2k), whose arctangent is the negative phase delay. -/
theorem transAmp_phase_ratio {ν k : ℝ} (hk : k ≠ 0) (hν : ν ≠ 0) :
    (transAmp ν k).im / (transAmp ν k).re = - ν / (2 * k) := by
  have hne : k ≠ 0 ∨ ν ≠ 0 := Or.inl hk
  rw [transAmp_re hne, transAmp_im hne]
  field_simp
  ring

/-- Interference density modulation between forward and backward waves. -/
theorem wave_interference_density (x : ℂ) (r : ℂ) :
    normSq (x + r) - (normSq x + normSq r) = 2 * (star x * r).re := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re]
  ring

/-- The cumulative forward phase function f(N) = N arctan(C / N) is bounded by C. -/
theorem cumulative_phase_le {C N : ℝ} (hC : 0 ≤ C) (hN : 0 < N) :
    YMEP.PhaseSlip.fN C N ≤ C :=
  YMEP.PhaseSlip.fN_le hC hN

/-- The vertex term vanishes at the reference anchor N = 207. -/
theorem deltaVertex_anchor_207 (ν C : ℝ) :
    YMEP.PhaseSlip.deltaVertex ν C 207 = 0 :=
  YMEP.PhaseSlip.deltaVertex_anchor ν C

/-- The Friedel term vanishes at the reference anchor N = 207. -/
theorem deltaFriedel_anchor_207 (A kF φ : ℝ) :
    YMEP.PhaseSlip.deltaFriedel A kF φ 207 = 0 :=
  YMEP.PhaseSlip.deltaFriedel_anchor A kF φ

/-- Exact cancellation of tension ξ in the Friedel slope A_F * K_F. -/
theorem friedel_slope_invariant {ξ R : ℝ} (hξ : ξ ≠ 0) (hR : R ≠ 0) :
    YMEP.PhaseSlip.AFriedel ξ (1 / R) * (3 / 2 * ξ) = (3 * √3 / 4) / R := by
  unfold YMEP.PhaseSlip.AFriedel
  exact YMEP.SlipTerms.friedel_slope hξ hR

/-- Total extended phase slip is bounded by 2 for all physical parameters. -/
theorem extended_slip_bounded {n ξ A kF φ sector N : ℝ}
    (hn : 0 < n) (hξ : 0 < ξ) (hN : 0 < N) (hA : 0 ≤ A) (hA' : A < 0.6) (hs : |sector| ≤ 0.12) :
    |YMEP.PhaseSlip.deltaSlip n ξ A kF φ sector N| ≤ 2 :=
  YMEP.PhaseSlip.abs_deltaSlip_le hn hξ hN hA hA' hs

/-- Physical mass formula for the extended phase-slip branch. -/
theorem extended_mass_eq_model (m₀ n ξ A kF φ sector N : ℝ) :
    m₀ * |N + YMEP.PhaseSlip.deltaSlip n ξ A kF φ sector N| =
      YMEP.Strand.strandMass m₀ N (YMEP.PhaseSlip.deltaSlip n ξ A kF φ sector N) := by
  simp [YMEP.Strand.strandMass]

/-- Attained subdivision chain cost for the extended phase-slip branch. -/
theorem extended_subdivision_attained (m₀ N : ℝ) (δ : ℝ) (t : ℕ → ℝ)
    (ht : ∀ i, 1 - (t i) ^ 2 ≠ 0) (n : ℕ) :
    m₀ * YMEP.SubdivisionBoundary.chain |N + δ| t
      (YMEP.SubdivisionBoundary.profile t 1) n =
      YMEP.Strand.strandMass m₀ N δ :=
  YMEP.SubdivisionBoundary.framing_cost m₀ N δ t ht n

end YMEP.ExtendedPhaseSlip
