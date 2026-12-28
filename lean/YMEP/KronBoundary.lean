import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Interior elimination with unitary phase transport

RSSET: Dörfler–Bullo, https://arxiv.org/abs/1102.2950,
https://motion.me.ucsb.edu/pdf/2011d-db.pdf, §II.
Only Schur elimination, positive weights, and path composition are transferred.
The variables here are complex quantum amplitudes with a unitary connection;
no electrical magnitudes or object types are imported.
-/
namespace YMEP.KronBoundary
open Complex
open scoped BigOperators

noncomputable def quadratic (A : ℝ) (b : ℂ) (c : ℝ) (z : ℂ) : ℝ :=
  A * normSq z - 2 * (star b * z).re + c

noncomputable def center (A : ℝ) (b : ℂ) : ℂ := (A⁻¹ : ℝ) • b
noncomputable def reduced (A : ℝ) (b : ℂ) (c : ℝ) : ℝ := c - normSq b / A

/-- Exact one-vertex Schur reduction, including the full nonnegative excess. -/
theorem square_completion {A : ℝ} (hA : A ≠ 0) (b z : ℂ) (c : ℝ) :
    quadratic A b c z = reduced A b c + A * normSq (z - center A b) := by
  simp [quadratic, reduced, center, Complex.normSq_apply,
    Complex.mul_re, Complex.sub_re, Complex.sub_im]
  field_simp
; ring

/-- The minimizing interior amplitude is constructed, not assumed. -/
theorem attained {A : ℝ} (hA : 0 < A) (b : ℂ) (c : ℝ) :
    quadratic A b c (center A b) = reduced A b c ∧
      ∀ z, reduced A b c ≤ quadratic A b c z := by
  constructor
  · rw [square_completion hA.ne']; simp
  · intro z
    rw [square_completion hA.ne']
    exact le_add_of_nonneg_right (mul_nonneg hA.le (Complex.normSq_nonneg _))

/-- Positivity of the parent form descends to the reduced boundary response. -/
theorem reduced_nonnegative {A : ℝ} (hA : 0 < A) (b : ℂ) (c : ℝ)
    (hpositive : ∀ z, 0 ≤ quadratic A b c z) : 0 ≤ reduced A b c := by
  rw [← (attained hA b c).1]
  exact hpositive _

variable {ι : Type*} [Fintype ι]

noncomputable def starEnergy (w : ι → ℝ) (v : ι → ℂ) (z : ℂ) : ℝ :=
  ∑ i, w i * normSq (z - v i)

/-- The vectors v are neighbor amplitudes already transported to this vertex's frame. -/
noncomputable def source (w : ι → ℝ) (v : ι → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * v i

theorem term_expansion (w : ℝ) (v z : ℂ) :
    w * normSq (z - v) = w * normSq z - 2 * w * (star v * z).re + w * normSq v := by
  simp [Complex.normSq_apply, Complex.mul_re]
; ring

theorem source_pairing (w : ι → ℝ) (v : ι → ℂ) (z : ℂ) :
    (star (source w v) * z).re = ∑ i, w i * (star (v i) * z).re := by
  simp [source, Finset.sum_mul, Complex.mul_re,
    mul_assoc]

/-- The local graph action is exactly the quadratic form being eliminated. -/
theorem star_expansion (w : ι → ℝ) (v : ι → ℂ) (z : ℂ) :
    starEnergy w v z = quadratic (∑ i, w i) (source w v) (∑ i, w i * normSq (v i)) z := by
  simp only [starEnergy, term_expansion, quadratic, source_pairing,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Attained reduction of a weighted phase-transport star on any finite neighbor set. -/
theorem star_minimum (w : ι → ℝ) (v : ι → ℂ) (hW : 0 < ∑ i, w i) :
    ∃ z, starEnergy w v z = reduced (∑ i, w i) (source w v) (∑ i, w i * normSq (v i)) ∧
      ∀ y, starEnergy w v z ≤ starEnergy w v y := by
  refine ⟨center (∑ i, w i) (source w v), ?_, ?_⟩
  · rw [star_expansion]; exact (attained hW _ _).1
  · intro y
    rw [star_expansion, star_expansion, (attained hW _ _).1]
    exact (attained hW _ _).2 y

/-- A positive graph action retains positivity after elimination. -/
theorem star_reduced_nonnegative (w : ι → ℝ) (v : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) :
    0 ≤ reduced (∑ i, w i) (source w v) (∑ i, w i * normSq (v i)) := by
  apply reduced_nonnegative hW
  intro z
  rw [← star_expansion]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg _)

/-- Common changes of quantum frame commute with the boundary reduction. -/
theorem reduced_gauge {ζ : ℂ} (hζ : normSq ζ = 1) (A c : ℝ) (b : ℂ) :
    reduced A (ζ * b) c = reduced A b c := by
  simp [reduced, Complex.normSq_mul, hζ]

/-- Edge transport composes along the path replacing an eliminated vertex. -/
noncomputable def pathPhase (p q : ℂ) : ℂ := star p * q

theorem path_compose (p r : ℂ) {q : ℂ} (hq : normSq q = 1) :
    pathPhase p q * pathPhase q r = pathPhase p r := by
  unfold pathPhase
  have he : q * star q = (1 : ℂ) := by
    simpa [Complex.star_def, hq] using Complex.mul_conj q
  calc
    star p * q * (star q * r) = star p * (q * star q) * r := by ring
    _ = star p * r := by rw [he]; ring

/-- A boundary-only nonlinear term survives elimination exactly. -/
theorem boundary_remainder {A : ℝ} (hA : 0 < A) (b : ℂ) (c R : ℝ) :
    quadratic A b c (center A b) + R = reduced A b c + R := by
  rw [(attained hA b c).1]

/-- Nonlinear interior terms are retained in a translated residual functional. -/
noncomputable def residual (A : ℝ) (b : ℂ) (V : ℂ → ℝ) (y : ℂ) : ℝ :=
  A * normSq y + V (center A b + y)

theorem nonlinear_shift {A : ℝ} (hA : A ≠ 0) (b : ℂ) (c : ℝ)
    (V : ℂ → ℝ) (y : ℂ) :
    quadratic A b c (center A b + y) + V (center A b + y) =
      reduced A b c + residual A b V y := by
  rw [square_completion hA]
  have he : center A b + y - center A b = y := by abel
  rw [he]
  unfold residual
  ring

/-- Constraint-preserving nonlinear reduction. No convexity of V, discarded
potential, or unrestricted replacement for the admissible class is assumed. -/
theorem constrained_minimum_iff {A : ℝ} (hA : A ≠ 0) (b : ℂ) (c : ℝ)
    (V : ℂ → ℝ) (D : Set ℂ) (y₀ : ℂ) :
    (center A b + y₀ ∈ D ∧ ∀ z ∈ D,
      quadratic A b c (center A b + y₀) + V (center A b + y₀) ≤
        quadratic A b c z + V z) ↔
    (center A b + y₀ ∈ D ∧ ∀ y, center A b + y ∈ D →
      residual A b V y₀ ≤ residual A b V y) := by
  constructor
  · rintro ⟨hD, hmin⟩
    refine ⟨hD, ?_⟩
    intro y hy
    have hh := hmin (center A b + y) hy
    rw [nonlinear_shift hA, nonlinear_shift hA] at hh
    linarith
  · rintro ⟨hD, hmin⟩
    refine ⟨hD, ?_⟩
    intro z hz
    have he : center A b + (z - center A b) = z := by abel
    have hh := hmin (z - center A b) (by rwa [he])
    calc
      quadratic A b c (center A b + y₀) + V (center A b + y₀) =
          reduced A b c + residual A b V y₀ := nonlinear_shift hA b c V y₀
      _ ≤ reduced A b c + residual A b V (z - center A b) := add_le_add_right hh _
      _ = quadratic A b c (center A b + (z - center A b)) +
          V (center A b + (z - center A b)) := (nonlinear_shift hA b c V _).symm
      _ = quadratic A b c z + V z := by rw [he]

/-- Successive exact eliminations transport the same joint minimum. -/
theorem recursive_minimum {X Y : Type*} (E : X → Y → ℝ) (S : X → ℝ)
    (r : X → Y) (x₀ : X) (hattain : ∀ x, E x (r x) = S x)
    (hbound : ∀ x y, S x ≤ E x y) (hmin : ∀ x, S x₀ ≤ S x) :
    ∀ x y, E x₀ (r x₀) ≤ E x y := by
  intro x y
  rw [hattain]
  exact (hmin x).trans (hbound x y)

end YMEP.KronBoundary
