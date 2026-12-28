import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import YMEP.StrandMass

/-!
# Helicity, saturated energy, and the strand mass

Source: the helicity-to-mass calculation in the author's older
`YM/DoubleSlit/SubAtomic/Simple.md`, especially lines 119–176.

The helicity formula and the energy bound/saturation are explicit hypotheses.
These proofs check their scalar consequences, not a field-theoretic helicity bound,
existence of a minimizing force-free field, or matching to a Yang–Mills mass scale.
The positive coefficient A absorbs the energy and helicity normalization conventions.
-/

namespace YMEP.HelicityMass

/-- Mass per unit effective winding, with physical light speed c. -/
noncomputable def massQuantum (A Φ c : ℝ) : ℝ := A * Φ ^ 2 / c ^ 2

theorem massQuantum_pos {A Φ c : ℝ} (hA : 0 < A) (hΦ : Φ ≠ 0) (hc : c ≠ 0) :
    0 < massQuantum A Φ c := by
  unfold massQuantum
  exact div_pos (mul_pos hA (sq_pos_of_ne_zero hΦ)) (sq_pos_of_ne_zero hc)

/-- A helicity-energy lower bound gives a lower bound on rest mass. -/
theorem mass_bound {A Φ c H E Q : ℝ} (hH : H = Φ ^ 2 * Q)
    (hE : A * |H| ≤ E) : massQuantum A Φ c * |Q| ≤ E / c ^ 2 := by
  rw [hH, abs_mul, abs_of_nonneg (sq_nonneg Φ)] at hE
  have hb := div_le_div_of_nonneg_right hE (sq_nonneg c)
  calc massQuantum A Φ c * |Q| = (A * (Φ ^ 2 * |Q|)) / c ^ 2 := by
         unfold massQuantum
         ring
       _ ≤ E / c ^ 2 := hb

/-- Saturation upgrades the bound to the exact linear absolute-winding mass rule. -/
theorem mass_eq {A Φ c H E Q : ℝ} (hH : H = Φ ^ 2 * Q)
    (hE : E = A * |H|) : E / c ^ 2 = massQuantum A Φ c * |Q| := by
  rw [hE, hH, abs_mul, abs_of_nonneg (sq_nonneg Φ)]
  unfold massQuantum
  ring

/-- Bare framed-knot mass, for an integer self-linking number. -/
theorem integer_mass {A Φ c H E : ℝ} (N : ℤ) (hH : H = Φ ^ 2 * (N : ℝ))
    (hE : E = A * |H|) : E / c ^ 2 = massQuantum A Φ c * |(N : ℝ)| :=
  mass_eq hH hE

/-- The corrected rule, conditional on applying the same helicity prescription to Q=N+δ. -/
theorem corrected_mass {A Φ c H E N δ : ℝ} (hH : H = Φ ^ 2 * (N + δ))
    (hE : E = A * |H|) :
    E / c ^ 2 = YMEP.Strand.strandMass (massQuantum A Φ c) N δ := by
  exact mass_eq hH hE

/-- Matching the helicity normalization to a chosen mass quantum fixes the coefficient. -/
theorem coefficient_matching {A Φ c m₀ : ℝ} (hΦ : Φ ≠ 0) (hc : c ≠ 0) :
    massQuantum A Φ c = m₀ ↔ A = m₀ * c ^ 2 / Φ ^ 2 := by
  unfold massQuantum
  constructor
  · intro h
    apply (eq_div_iff (pow_ne_zero 2 hΦ)).mpr
    exact (div_eq_iff (pow_ne_zero 2 hc)).mp h
  · intro h
    rw [h]
    field_simp

/-- A scale identification is additional input, from which the corresponding mass rule follows. -/
theorem mass_from_scale {A Φ c H E Q c₀ Λ : ℝ} (hH : H = Φ ^ 2 * Q)
    (hE : E = A * |H|) (hscale : massQuantum A Φ c = c₀ * Λ) :
    E / c ^ 2 = (c₀ * Λ) * |Q| := by
  rw [mass_eq hH hE, hscale]

end YMEP.HelicityMass
