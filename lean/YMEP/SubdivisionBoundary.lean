import YMEP.KronBoundary
import YMEP.NormalDiskEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete framing extension invariant under subdivision

RSSET source: Bahr–Dittrich–Steinhaus https://arxiv.org/html/1101.4775, §3.
Only the perfect quadratic endpoint action and its elimination identity cross.
The dimensionless κ below is the covariant framing modulus, t is its harmonic
transfer, and neither oscillator magnitudes nor a time interpretation is imported.
-/
namespace YMEP.SubdivisionBoundary
open scoped BigOperators

noncomputable def cell (κ t x y : ℝ) : ℝ :=
  κ * ((1 + t ^ 2) * (x ^ 2 + y ^ 2) - 4 * t * x * y) / (1 - t ^ 2)

/-- Exact elimination of the next amplitude in the presence of its boundary response. -/
theorem cell_completion {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) (κ x y : ℝ) :
    cell κ t x y + κ * y ^ 2 =
      κ * x ^ 2 + (2 * κ / (1 - t ^ 2)) * (y - t * x) ^ 2 := by
  unfold cell
  field_simp
; ring

theorem cell_minimum {κ t : ℝ} (hκ : 0 ≤ κ) (ht : t ^ 2 < 1) (x : ℝ) :
    cell κ t x (t * x) + κ * (t * x) ^ 2 = κ * x ^ 2 ∧
      ∀ y, κ * x ^ 2 ≤ cell κ t x y + κ * y ^ 2 := by
  have hd : 0 < 1 - t ^ 2 := by linarith
  constructor
  · rw [cell_completion hd.ne']; simp
  · intro y
    rw [cell_completion hd.ne']
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

noncomputable def chain (κ : ℝ) (t u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, cell κ (t i) (u i) (u (i + 1))) + κ * (u n) ^ 2

/-- Exact telescoping for an arbitrary finite subdivision. -/
theorem chain_excess (κ : ℝ) (t u : ℕ → ℝ)
    (ht : ∀ i, 1 - (t i) ^ 2 ≠ 0) (n : ℕ) :
    chain κ t u n = κ * (u 0) ^ 2 +
      ∑ i ∈ Finset.range n, (2 * κ / (1 - (t i) ^ 2)) * (u (i + 1) - t i * u i) ^ 2 := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    have he := cell_completion (ht n) κ (u n) (u (n + 1))
    simp only [chain, Finset.sum_range_succ] at ih ⊢
    linarith

noncomputable def profile (t : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  a * ∏ i ∈ Finset.range n, t i

theorem profile_step (t : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    profile t a (n + 1) = t n * profile t a n := by
  simp [profile, Finset.prod_range_succ]
  ring

/-- The witness is transported across every subdivision, with no spacing selected. -/
theorem chain_attained (κ : ℝ) (t : ℕ → ℝ) (a : ℝ)
    (ht : ∀ i, 1 - (t i) ^ 2 ≠ 0) (n : ℕ) :
    chain κ t (profile t a) n = κ * a ^ 2 := by
  rw [chain_excess κ t _ ht]
  simp_rw [profile_step]
  simp [profile]

theorem chain_lower_bound {κ : ℝ} (hκ : 0 ≤ κ) (t u : ℕ → ℝ)
    (ht : ∀ i, (t i) ^ 2 < 1) (n : ℕ) :
    κ * (u 0) ^ 2 ≤ chain κ t u n := by
  rw [chain_excess κ t u (fun i => ne_of_gt (by linarith [ht i]))]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity [ht i]) (sq_nonneg _)

noncomputable def diagonal (κ t : ℝ) : ℝ := κ * (1 + t ^ 2) / (1 - t ^ 2)
noncomputable def coupling (κ t : ℝ) : ℝ := 2 * κ * t / (1 - t ^ 2)

/-- The invariant of the endpoint action fixes the boundary modulus. -/
theorem determinant {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) (κ : ℝ) :
    diagonal κ t ^ 2 - coupling κ t ^ 2 = κ ^ 2 := by
  unfold diagonal coupling
  field_simp
; ring

/-- A nonnegative response satisfying the Schur fixed-point equation is unique. -/
theorem response_unique {κ t R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (ht : 1 - t ^ 2 ≠ 0)
    (hfixed : R * (diagonal κ t + R) =
      diagonal κ t * (diagonal κ t + R) - coupling κ t ^ 2) : R = κ := by
  have hd := determinant ht κ
  have he : R ^ 2 = κ ^ 2 := by nlinarith
  exact (sq_eq_sq₀ hR hκ).mp he

/-- The derived discrete response reproduces the framing mass normalization. -/
theorem framing_cost (m₀ N δ : ℝ) (t : ℕ → ℝ)
    (ht : ∀ i, 1 - (t i) ^ 2 ≠ 0) (n : ℕ) :
    m₀ * chain |N + δ| t (profile t 1) n = YMEP.Strand.strandMass m₀ N δ := by
  rw [chain_attained _ _ _ ht]
  simp [YMEP.Strand.strandMass]

/-- Actual harmonic transfers meet the nondegeneracy condition for q≠0. -/
theorem harmonic_transfer_bound {q h : ℝ} (hq : q ≠ 0) (hh : 0 < h) :
    (YMEP.NormalDisk.extension q 1 h) ^ 2 < 1 := by
  simp only [YMEP.NormalDisk.extension, one_mul]
  have hqpos := abs_pos.mpr hq
  have he : Real.exp (-|q| * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-|q| * h)
  nlinarith

/-- No arbitrary step scale or cell count enters the nonzero framing mass. -/
theorem harmonic_framing_cost {N δ : ℝ} (hq : N + δ ≠ 0) (m₀ : ℝ)
    (h : ℕ → ℝ) (hh : ∀ i, 0 < h i) (n : ℕ) :
    m₀ * chain |N + δ| (fun i => YMEP.NormalDisk.extension (N + δ) 1 (h i))
      (profile (fun i => YMEP.NormalDisk.extension (N + δ) 1 (h i)) 1) n =
      YMEP.Strand.strandMass m₀ N δ := by
  apply framing_cost
  intro i
  exact ne_of_gt (by linarith [harmonic_transfer_bound hq (hh i)])

/-- At zero index use the regular free-cell limit, not a singular 0/0 substitution. -/
noncomputable def freeCell (h x y : ℝ) : ℝ := (y - x) ^ 2 / h

theorem free_cell_minimum {h : ℝ} (hh : 0 < h) (x : ℝ) :
    freeCell h x x = 0 ∧ ∀ y, 0 ≤ freeCell h x y := by
  constructor
  · simp [freeCell]
  · intro y; unfold freeCell; positivity

theorem zero_chain (h : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, freeCell (h i) a a) = 0 := by
  simp [freeCell]

/-- The zero-mode response is also the unique nonnegative Schur fixed point. -/
theorem free_response_unique (A R : ℝ)
    (hfixed : R * (A + R) = A * (A + R) - A ^ 2) : R = 0 := by
  nlinarith [sq_nonneg R]

/-- The positive response is forced by the quadratic invariant q². -/
theorem response_from_invariant {A B q R : ℝ} (hR : 0 ≤ R)
    (hinvariant : A ^ 2 - B ^ 2 = q ^ 2)
    (hfixed : R * (A + R) = A * (A + R) - B ^ 2) : R = |q| := by
  have he : R ^ 2 = |q| ^ 2 := by nlinarith [sq_abs q]
  exact (sq_eq_sq₀ hR (abs_nonneg q)).mp he

theorem cell_on_profile {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) (κ x : ℝ) :
    cell κ t x (t * x) = κ * x ^ 2 * (1 - t ^ 2) := by
  have he := cell_completion ht κ x (t * x)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
  nlinarith

/-- Direct integral check on the harmonic extension, connecting discrete slices
with the continuum action already formalized in NormalDiskEnergy. -/
theorem slice_integral (q a h : ℝ) :
    (∫ x in (0 : ℝ)..h, YMEP.NormalDisk.density q
      (YMEP.NormalDisk.extension q a x) (YMEP.NormalDisk.slope q a x)) =
      |q| * a ^ 2 - |q| * (YMEP.NormalDisk.extension q a h) ^ 2 := by
  have hd : ∀ x, HasDerivAt (fun y => -|q| * (YMEP.NormalDisk.extension q a y) ^ 2)
      (YMEP.NormalDisk.density q (YMEP.NormalDisk.extension q a x)
        (YMEP.NormalDisk.slope q a x)) x := by
    intro x
    convert ((YMEP.NormalDisk.extension_hasDeriv q a x).pow 2).const_mul (-|q|) using 1
    unfold YMEP.NormalDisk.density YMEP.NormalDisk.slope
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [← sq_abs q]
    ring
  have hi : IntervalIntegrable (fun x => YMEP.NormalDisk.density q
      (YMEP.NormalDisk.extension q a x) (YMEP.NormalDisk.slope q a x)) MeasureTheory.volume 0 h := by
    apply Continuous.intervalIntegrable
    unfold YMEP.NormalDisk.density YMEP.NormalDisk.slope YMEP.NormalDisk.extension
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  have hb : YMEP.NormalDisk.extension q a 0 = a := by simp [YMEP.NormalDisk.extension]
  rw [hb] at he
  linarith

/-- Each exact discrete slice equals its actual integrated extension energy. -/
theorem cell_eq_slice {q h : ℝ} (hq : q ≠ 0) (hh : 0 < h) (a : ℝ) :
    cell |q| (YMEP.NormalDisk.extension q 1 h) a (YMEP.NormalDisk.extension q a h) =
      ∫ x in (0 : ℝ)..h, YMEP.NormalDisk.density q
        (YMEP.NormalDisk.extension q a x) (YMEP.NormalDisk.slope q a x) := by
  have ht : 1 - (YMEP.NormalDisk.extension q 1 h) ^ 2 ≠ 0 :=
    ne_of_gt (by linarith [harmonic_transfer_bound hq hh])
  have ha : YMEP.NormalDisk.extension q a h = YMEP.NormalDisk.extension q 1 h * a := by
    simp [YMEP.NormalDisk.extension]; ring
  rw [ha, cell_on_profile ht, slice_integral, ha]
  ring

end YMEP.SubdivisionBoundary
