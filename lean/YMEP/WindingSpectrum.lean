import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import YMEP.StrandMass

/-!
# Dimensionless circle holonomy and shifted mode labels

Retrieved structure: Barrett–Kerr–Louko, A topological state sum model for
fermions on the circle, Appendix B, https://arxiv.org/pdf/1211.4557 .
Only the integer mode label, holonomy angle and differential eigen-equation
are transported. No length, unit, mass value, or source field type is imported.
This module does not identify EP's mass operator with a circle operator or
prove that the prescribed N-dependent slips are its holonomies.
-/

namespace YMEP.WindingSpectrum

noncomputable def phase (q : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * q : ℝ) : ℂ) * Complex.I)

/-- Holonomy determines a dimensionless spectral index up to an integer. -/
theorem phase_eq_iff (q δ : ℝ) : phase q = phase δ ↔ ∃ n : ℤ, q = (n : ℝ) + δ := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, mul_zero,
      sub_zero] at h
    norm_num at h
    have he : (2 * Real.pi) * q = (2 * Real.pi) * ((n : ℝ) + δ) := by nlinarith [h]
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) he
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- Entire extension of the Fourier mode, restricted to the real circle in applications. -/
noncomputable def wave (q : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (q : ℂ) * z)

/-- Differential eigen-equation of the first-order mode generator. -/
theorem wave_hasDerivAt (q : ℝ) (z : ℂ) :
    HasDerivAt (wave q) (Complex.I * (q : ℂ) * wave q z) z := by
  change HasDerivAt (fun x : ℂ => Complex.exp (Complex.I * (q : ℂ) * x)) _ z
  have h := (((hasDerivAt_id z).const_mul (Complex.I * (q : ℂ))).cexp)
  simpa [wave, mul_assoc, mul_comm, mul_left_comm] using h

/-- The mode multiplier after one loop is exactly its holonomy. -/
theorem wave_monodromy (q : ℝ) (z : ℂ) :
    wave q (z + (2 * Real.pi : ℝ)) = phase q * wave q z := by
  unfold wave phase
  rw [mul_add, Complex.exp_add]
  push_cast
  ring_nf

/-- Quantization is necessary and sufficient for the boundary phase at every point. -/
theorem boundary_iff (q δ : ℝ) :
    (∀ z : ℂ, wave q (z + (2 * Real.pi : ℝ)) = phase δ * wave q z) ↔
      ∃ n : ℤ, q = (n : ℝ) + δ := by
  constructor
  · intro h
    apply (phase_eq_iff q δ).mp
    have hz := h 0
    rw [wave_monodromy] at hz
    simpa [wave] using hz
  · intro h z
    rw [wave_monodromy, (phase_eq_iff q δ).mpr h]

/-- A nonnegative mass with the squared spectral dispersion has a unique absolute-value rule.
The dispersion hypothesis remains explicit; a mode quantization alone does not imply it. -/
theorem mass_of_squared_dispersion {m m₀ q : ℝ} (hm : 0 ≤ m) (hm₀ : 0 ≤ m₀)
    (hdisp : m ^ 2 = m₀ ^ 2 * q ^ 2) : m = m₀ * |q| := by
  have he : (m₀ * |q|) ^ 2 = m₀ ^ 2 * q ^ 2 := by rw [mul_pow, sq_abs]
  have hp : 0 ≤ m₀ * |q| := mul_nonneg hm₀ (abs_nonneg q)
  nlinarith [sq_nonneg (m - m₀ * |q|)]

/-- Combined circle-index and positive-dispersion implication. -/
theorem strand_mass_from_boundary {m m₀ q δ : ℝ} (hm : 0 ≤ m) (hm₀ : 0 ≤ m₀)
    (hdisp : m ^ 2 = m₀ ^ 2 * q ^ 2) (hphase : phase q = phase δ) :
    ∃ n : ℤ, q = (n : ℝ) + δ ∧ m = YMEP.Strand.strandMass m₀ (n : ℝ) δ := by
  obtain ⟨n, hn⟩ := (phase_eq_iff q δ).mp hphase
  refine ⟨n, hn, ?_⟩
  rw [mass_of_squared_dispersion hm hm₀ hdisp, hn]
  rfl

end YMEP.WindingSpectrum
