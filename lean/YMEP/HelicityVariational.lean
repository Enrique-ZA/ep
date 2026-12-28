import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import YMEP.HelicityMass

/-!
# Dimensionless linking and constrained quadratic energy

RSSET sources (retrieved 2026-11-03):
* Khesin–Saldanha, Relative helicity and tiling twist, Proposition 9.1:
  https://www.math.toronto.edu/khesin/papers/TwistHelicityTAMS.pdf
* Gerner, Theorem 2.1 and inequalities (2.2)–(2.3):
  https://arxiv.org/html/1907.05727
* Komendarczyk, constraint distinction and Theorem A:
  https://arxiv.org/abs/2001.04616

Cargo: bilinear linking contraction, quadratic forms, spectral weights, and
constraint sets only. No source-domain constants, units, or physical types.
The spectral witness below minimizes over helicity alone. It does not prove
that the witness has the EP knot topology or fixed flux.
-/

namespace YMEP.HelicityVar

open Finset

/-- A framed linking matrix with common entry N contracts to N times total flux squared.
The geometric assertion that all entries equal N is an explicit input. -/
theorem linking_contraction {ι : Type*} [Fintype ι] (L : ι → ι → ℝ)
    (f : ι → ℝ) (N : ℝ) (hL : ∀ i j, L i j = N) :
    (∑ i, ∑ j, L i j * f i * f j) = N * (∑ i, f i) ^ 2 := by
  simp_rw [hL]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Operator-norm version of the quadratic realizability inequality. -/
theorem quadratic_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : V →L[ℝ] V) (b : V) :
    |inner ℝ (K b) b| ≤ ‖K‖ * ‖b‖ ^ 2 := by
  calc |inner ℝ (K b) b| ≤ ‖K b‖ * ‖b‖ := abs_real_inner_le_norm _ _
       _ ≤ (‖K‖ * ‖b‖) * ‖b‖ :=
         mul_le_mul_of_nonneg_right (K.le_opNorm b) (norm_nonneg b)
       _ = ‖K‖ * ‖b‖ ^ 2 := by ring

noncomputable def energy {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  (∑ i, w i) / 2

noncomputable def helicity {ι : Type*} [Fintype ι] (μ w : ι → ℝ) : ℝ :=
  ∑ i, μ i * w i

/-- w_i are nonnegative squared mode amplitudes. -/
theorem realizability {ι : Type*} [Fintype ι] (μ w : ι → ℝ) {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, |μ i| ≤ ρ) :
    |helicity μ w| ≤ 2 * ρ * energy w := by
  unfold helicity energy
  calc |∑ i, μ i * w i| ≤ ∑ i, |μ i * w i| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i, ρ * w i := by
         apply Finset.sum_le_sum
         intro i _
         rw [abs_mul, abs_of_nonneg (hw i)]
         exact mul_le_mul_of_nonneg_right (hμ i) (hw i)
       _ = 2 * ρ * ((∑ i, w i) / 2) := by rw [← Finset.mul_sum]; ring

/-- The normalization for E=one-half the square norm is A=1/(2ρ). -/
theorem energy_bound {ι : Type*} [Fintype ι] (μ w : ι → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ∀ i, 0 ≤ w i) (hμ : ∀ i, |μ i| ≤ ρ) :
    |helicity μ w| / (2 * ρ) ≤ energy w := by
  exact (div_le_iff₀ (by positivity)).mpr (by
    simpa [mul_comm] using realizability μ w hw hμ)

/-- Exact excess decomposition; this identifies the additional saturation condition. -/
theorem excess_identity {ι : Type*} [Fintype ι] (μ w : ι → ℝ) (ρ s : ℝ) :
    2 * ρ * energy w - s * helicity μ w = ∑ i, (ρ - s * μ i) * w i := by
  unfold energy helicity
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Equality requires every occupied mode to have zero spectral penalty. -/
theorem saturation_iff {ι : Type*} [Fintype ι] (μ w : ι → ℝ) (ρ s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ ρ - s * μ i) :
    2 * ρ * energy w = s * helicity μ w ↔
      ∀ i, (ρ - s * μ i) * w i = 0 := by
  rw [← sub_eq_zero, excess_identity]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hw i))
    |>.trans (by simp)

/-- Explicit witness for any nonnegative helicity, given an extremal positive mode. -/
theorem positive_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (i₀ : ι) {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h)
    (hi : μ i₀ = ρ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ helicity μ w = h ∧
      energy w = h / (2 * ρ) := by
  refine ⟨fun i => if i = i₀ then h / ρ else 0, ?_, ?_, ?_⟩
  · intro i; dsimp; split_ifs <;> positivity
  · simp [helicity, hi]; field_simp
  · simp [energy]; ring

/-- Negative helicity uses an extremal negative mode; sign symmetry is an extra spectral property. -/
theorem negative_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (i₀ : ι) {ρ h : ℝ} (hρ : 0 < ρ) (hh : h ≤ 0)
    (hi : μ i₀ = -ρ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ helicity μ w = h ∧
      energy w = -h / (2 * ρ) := by
  refine ⟨fun i => if i = i₀ then -h / ρ else 0, ?_, ?_, ?_⟩
  · intro i; dsimp; split_ifs
    · exact div_nonneg (neg_nonneg.mpr hh) hρ.le
    · norm_num
  · simp [helicity, hi]; field_simp
  · simp [energy]; ring

/-- Explicit minimum-energy witnesses at every helicity when both spectral endpoints exist. -/
theorem all_helicity_witnesses {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (ip im : ι) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : μ ip = ρ) (hm : μ im = -ρ) (h : ℝ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ helicity μ w = h ∧
      energy w = |h| / (2 * ρ) := by
  by_cases hh : 0 ≤ h
  · simpa [abs_of_nonneg hh] using positive_witness μ ip hρ hh hp
  · have hn : h ≤ 0 := le_of_not_ge hh
    simpa [abs_of_nonpos hn] using negative_witness μ im hρ hn hm

/-- A feasible saturating witness is a global minimum on the helicity constraint set. -/
theorem witness_is_minimum {ι : Type*} [Fintype ι] (μ w₀ : ι → ℝ) {ρ h : ℝ}
    (hρ : 0 < ρ) (hμ : ∀ i, |μ i| ≤ ρ)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hH : helicity μ w₀ = h)
    (hE : energy w₀ = |h| / (2 * ρ)) :
    (∀ i, 0 ≤ w₀ i) ∧ helicity μ w₀ = h ∧
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → helicity μ w = h → energy w₀ ≤ energy w := by
  refine ⟨hw₀, hH, ?_⟩
  intro w hw hh
  rw [hE, ← hh]
  exact energy_bound μ w hρ hw hμ

/-- The energy inequality is derived, rather than supplied as a mass-bound hypothesis. -/
theorem mass_bound_from_spectrum {ι : Type*} [Fintype ι] (μ w : ι → ℝ)
    {ρ Φ c Q : ℝ} (hρ : 0 < ρ) (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ i, |μ i| ≤ ρ) (hlink : helicity μ w = Φ ^ 2 * Q) :
    YMEP.HelicityMass.massQuantum (1 / (2 * ρ)) Φ c * |Q| ≤ energy w / c ^ 2 := by
  have hb : (1 / (2 * ρ)) * |helicity μ w| ≤ energy w := by
    simpa [div_eq_mul_inv, mul_comm] using energy_bound μ w hρ hw hμ
  exact YMEP.HelicityMass.mass_bound hlink hb

/-- In the helicity-only spectral class, extrema of both signs construct the mass-rule witness.
This does not assert that those weights are realizable by a given knot with fixed flux. -/
theorem spectral_mass_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (ip im : ι) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : μ ip = ρ) (hm : μ im = -ρ) (Φ c Q : ℝ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ helicity μ w = Φ ^ 2 * Q ∧
      energy w / c ^ 2 = YMEP.HelicityMass.massQuantum (1 / (2 * ρ)) Φ c * |Q| := by
  obtain ⟨w, hw, hh, he⟩ := all_helicity_witnesses μ ip im hρ hp hm (Φ ^ 2 * Q)
  refine ⟨w, hw, hh, ?_⟩
  have hs : energy w = (1 / (2 * ρ)) * |helicity μ w| := by rw [he, hh]; ring
  exact YMEP.HelicityMass.mass_eq hh hs

/-- Certificate of the constraint-set obstruction: fixed first mode weight and helicity
can force energy strictly above the helicity-only lower bound. Values are dimensionless
counterexample coordinates, not imported physical magnitudes. -/
theorem extra_constraint_gap (w : Fin 2 → ℝ) (hflux : w 0 = 1)
    (hh : helicity ![1, (1/2 : ℝ)] w = 2) :
    energy w = 3 / 2 ∧ |helicity ![1, (1/2 : ℝ)] w| / (2 * 1) < energy w := by
  have hw1 : w 1 = 2 := by
    simp [helicity, Fin.sum_univ_two, hflux] at hh
    linarith
  have he : energy w = 3 / 2 := by norm_num [energy, Fin.sum_univ_two, hflux, hw1]
  rw [he, hh]
  norm_num

/-- The extra-constraint example is feasible. -/
theorem extra_constraint_feasible :
    (∀ i : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) i) ∧
    helicity ![1, (1/2 : ℝ)] ![1, 2] = 2 := by
  constructor
  · intro i; fin_cases i <;> norm_num
  · norm_num [helicity, Fin.sum_univ_two]

end YMEP.HelicityVar
