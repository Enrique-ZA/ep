import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic
import YMEP.StrandEquation
import YMEP.StrandMass
import YMEP.PNBridge
import YMEP.AlphaParams
import YMEP.KronBoundary
import YMEP.SubdivisionBoundary
import YMEP.NormalDiskEnergy

/-!
# Cayley boundary transport, induced phase slip, and nonlinear pinning residual

RSSET primary sources:
- Kottos–Smilansky https://arxiv.org/abs/nlin/0207049: Cayley transform from
  Hermitian boundary conditions to unitary scattering matrices on graphs.
- Behrndt–Malamud–Neidhardt https://arxiv.org/abs/1511.02376: Dirichlet-to-Neumann
  maps and unitary scattering representations.
- van der Schaft–Besselink–Huijzer DOI 10.1109/LCSYS.2024.3398194: Nonlinear Kron
  reduction and preserved residual functionals.

Dimensionless mathematical cargo only: the Cayley transform `(k - iR)/(k + iR)`,
its exact unitarity, trigonometric representation `exp(-2i arctan(R/k))`, loop composition,
induced winding slip, and retention of the periodic pinning residual.
-/

namespace YMEP.BoundaryPhase

open Complex
open Real

/-- Cayley transform of a real boundary response R at wavenumber k. -/
noncomputable def cayley (R k : ℝ) : ℂ :=
  ((k : ℂ) - I * (R : ℂ)) / ((k : ℂ) + I * (R : ℂ))

/-- Exact unitarity: the Cayley transform has unit modulus on any non-degenerate channel. -/
theorem cayley_normSq {R k : ℝ} (h : k ≠ 0 ∨ R ≠ 0) :
    normSq (cayley R k) = 1 := by
  have hpos : 0 < k ^ 2 + R ^ 2 := by
    cases h with
    | inl hk => positivity
    | inr hR => positivity
  simp only [cayley, normSq_div]
  have hnum : normSq ((k : ℂ) - I * (R : ℂ)) = k ^ 2 + R ^ 2 := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  have hden : normSq ((k : ℂ) + I * (R : ℂ)) = k ^ 2 + R ^ 2 := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hnum, hden]
  exact div_self hpos.ne'

/-- Unitarity as an algebraic operator identity. -/
theorem cayley_unitary {R k : ℝ} (h : k ≠ 0 ∨ R ≠ 0) :
    star (cayley R k) * cayley R k = 1 := by
  have hns := cayley_normSq h
  rw [mul_comm]
  simpa [Complex.star_def, hns] using Complex.mul_conj (cayley R k)

theorem cayley_re {R k : ℝ} (h : k ≠ 0 ∨ R ≠ 0) :
    (cayley R k).re = (k ^ 2 - R ^ 2) / (k ^ 2 + R ^ 2) := by
  have hpos : 0 < k ^ 2 + R ^ 2 := by
    cases h with
    | inl hk => positivity
    | inr hR => positivity
  simp only [cayley, div_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply]
  ring_nf

theorem cayley_im {R k : ℝ} (h : k ≠ 0 ∨ R ≠ 0) :
    (cayley R k).im = -(2 * k * R) / (k ^ 2 + R ^ 2) := by
  have hpos : 0 < k ^ 2 + R ^ 2 := by
    cases h with
    | inl hk => positivity
    | inr hR => positivity
  simp only [cayley, div_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_apply]
  ring_nf

theorem cos_two_arctan (x : ℝ) :
    Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hs : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hdiv : (1 / Real.sqrt (1 + x ^ 2)) ^ 2 = 1 / (1 + x ^ 2) := by
    rw [div_pow, one_pow, hs]
  rw [hdiv]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem sin_two_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = (2 * x) / (1 + x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hs : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hmul : (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) = x / (1 + x ^ 2) := by
    rw [div_mul_div_comm, mul_one, ← sq, hs]
  calc
    2 * (x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2)) =
        2 * ((x / Real.sqrt (1 + x ^ 2)) * (1 / Real.sqrt (1 + x ^ 2))) := by ring
    _ = 2 * (x / (1 + x ^ 2)) := by rw [hmul]
    _ = (2 * x) / (1 + x ^ 2) := by ring

theorem cos_two_arctan_ratio {R k : ℝ} (hk : k ≠ 0) :
    Real.cos (2 * Real.arctan (R / k)) = (k ^ 2 - R ^ 2) / (k ^ 2 + R ^ 2) := by
  rw [cos_two_arctan]
  have hd : 1 + (R / k) ^ 2 ≠ 0 := by positivity
  have hden : k ^ 2 + R ^ 2 ≠ 0 := by positivity
  field_simp

theorem sin_two_arctan_ratio {R k : ℝ} (hk : k ≠ 0) :
    Real.sin (2 * Real.arctan (R / k)) = (2 * k * R) / (k ^ 2 + R ^ 2) := by
  rw [sin_two_arctan]
  have hd : 1 + (R / k) ^ 2 ≠ 0 := by positivity
  have hden : k ^ 2 + R ^ 2 ≠ 0 := by positivity
  field_simp

/-- Trigonometric representation: the Cayley transform is a pure phase exp(-2i arctan(R/k)). -/
theorem cayley_eq_trig {R k : ℝ} (hk : 0 < k) :
    cayley R k = (Real.cos (-(2 * Real.arctan (R / k))) : ℂ) +
      I * (Real.sin (-(2 * Real.arctan (R / k))) : ℂ) := by
  have hne : k ≠ 0 ∨ R ≠ 0 := Or.inl hk.ne'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [cayley_re hne, Real.cos_neg, cos_two_arctan_ratio hk.ne']
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, mul_zero, Complex.I_im, one_mul]
    rw [cayley_im hne, Real.sin_neg, sin_two_arctan_ratio hk.ne']
    ring

theorem exp_I_mul (θ : ℝ) :
    Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) := by
  have he := Complex.cos_add_sin_I (θ : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  have hr : I * (θ : ℂ) = (θ : ℂ) * I := by ring
  rw [hr, ← he]
  ring

/-- Complex exponential representation of the unitary boundary transport. -/
theorem cayley_eq_exp {R k : ℝ} (hk : 0 < k) :
    cayley R k = Complex.exp (I * (((-2 * Real.arctan (R / k) : ℝ) : ℂ))) := by
  rw [cayley_eq_trig hk, exp_I_mul]
  have he : -(2 * Real.arctan (R / k)) = -2 * Real.arctan (R / k) := by ring
  rw [he]

/-- Loop holonomy composes phases under m successive crossings. -/
theorem cayley_loop_pow {R k : ℝ} (hk : 0 < k) (m : ℕ) :
    (cayley R k) ^ m = Complex.exp (I * (((-2 * m : ℝ) * Real.arctan (R / k) : ℝ) : ℂ)) := by
  rw [cayley_eq_exp hk]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Bare winding slip from loop phase divided by 2π. -/
noncomputable def bareSlip (m R k : ℝ) : ℝ := - (m / π) * Real.arctan (R / k)

/-- For a ribbon crossing itself twice (m = 2), the loop slip matches the ring model. -/
theorem bareSlip_two (R k : ℝ) :
    bareSlip 2 R k = - (2 / π) * Real.arctan (R / k) := by
  unfold bareSlip
  ring

theorem bareSlip_eq_ringSlip (R k : ℝ) :
    bareSlip 2 R k = - YMEP.PNBridge.ringSlip 2 (R / k) := by
  unfold bareSlip YMEP.PNBridge.ringSlip
  ring

/-- Radiative dressing matches the Peierls–Nabarro slip δ_PN. -/
theorem dressedSlip_eq_deltaPN (α n N : ℝ) (hN : N ≠ 0) :
    bareSlip 2 n N * (1 + α * (n + π)) = YMEP.AlphaParams.deltaPN α n N := by
  rw [bareSlip_eq_ringSlip]
  have he := YMEP.PNBridge.deltaPN_eq_ringSlip α n N hN
  linarith

/-- Mass formula derived from the dressed boundary slip and framing extension response. -/
theorem framing_mass_eq_model (m₀ α n N : ℝ) (hN : N ≠ 0) :
    m₀ * |N + bareSlip 2 n N * (1 + α * (n + π))| =
      YMEP.Strand.strandMass m₀ N (YMEP.AlphaParams.deltaPN α n N) := by
  rw [dressedSlip_eq_deltaPN α n N hN]
  simp [YMEP.Strand.strandMass]

/-! ## Retained nonlinear residual -/

/-- The periodic pinning potential residual from eliminated interior coordinates. -/
noncomputable def pinningResidual (A K y₀ y : ℝ) : ℝ :=
  A * y ^ 2 + K * (1 - Real.cos (y₀ + y))

/-- The periodic residual is nonnegative for positive stiffness and pinning. -/
theorem pinningResidual_nonneg {A K y₀ y : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) :
    0 ≤ pinningResidual A K y₀ y := by
  unfold pinningResidual
  have hcos : Real.cos (y₀ + y) ≤ 1 := Real.cos_le_one _
  have hp : 0 ≤ 1 - Real.cos (y₀ + y) := by linarith
  positivity

/-- The unshifted residual attains its absolute minimum zero at zero displacement. -/
theorem pinningResidual_zero_attained {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) :
    pinningResidual A K 0 0 = 0 ∧ ∀ y, 0 ≤ pinningResidual A K 0 y := by
  constructor
  · simp [pinningResidual]
  · intro y
    exact pinningResidual_nonneg hA hK

/-- Bounded excess: the nonlinear residual never exceeds the quadratic cost plus 2K. -/
theorem pinningResidual_le {A K y₀ y : ℝ} (hK : 0 ≤ K) :
    pinningResidual A K y₀ y ≤ A * y ^ 2 + 2 * K := by
  unfold pinningResidual
  have hcos : -1 ≤ Real.cos (y₀ + y) := Real.neg_one_le_cos _
  have hp : 1 - Real.cos (y₀ + y) ≤ 2 := by linarith
  nlinarith

/-- Exact connection between the discrete subdivision response and the physical mass. -/
theorem physical_mass_attained (m₀ N δ : ℝ) (t : ℕ → ℝ)
    (ht : ∀ i, 1 - (t i) ^ 2 ≠ 0) (n : ℕ) :
    m₀ * YMEP.SubdivisionBoundary.chain |N + δ| t
      (YMEP.SubdivisionBoundary.profile t 1) n =
      YMEP.Strand.strandMass m₀ N δ := by
  exact YMEP.SubdivisionBoundary.framing_cost m₀ N δ t ht n

end YMEP.BoundaryPhase
