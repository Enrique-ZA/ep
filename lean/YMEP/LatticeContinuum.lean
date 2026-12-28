import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Quantitative lattice–continuum matching for the pinned strand action

RSSET provenance: E. Süli, Finite Element Methods for PDEs,
https://people.maths.ox.ac.uk/suli/fem.pdf , section 2 (affine interpolation).
The local action is the FK/sine-Gordon action of EP section 6.1, not a
replacement quadratic action. Piecewise affine interpolation reproduces its
elastic energy exactly. The cosine potential quadrature error is controlled
by its Lipschitz constant and the mesh size times total variation.
Theorems below compare energies on the specified interpolants. They do not
assume or assert convergence of every unconstrained lattice minimizer.
-/

namespace YMEP.LatticeContinuum

open Real Finset Filter
open scoped Topology

noncomputable def affine (a b t : ℝ) : ℝ := a + (b - a) * t
noncomputable def potential (u : ℝ) : ℝ := 1 - cos u

theorem potential_nonneg (u : ℝ) : 0 ≤ potential u := by
  unfold potential
  linarith [cos_le_one u]

theorem potential_lipschitz (u v : ℝ) : |potential u - potential v| ≤ |u - v| := by
  simpa only [potential, sub_sub_sub_cancel_left, abs_sub_comm] using abs_cos_sub_cos_le v u

theorem affine_displacement (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |affine a b t - a| = t * |b - a| := by
  simp [affine, abs_mul, abs_of_nonneg ht, mul_comm]

/-- The onsite potential error is bounded without a small-amplitude expansion. -/
theorem potential_affine_bound (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |potential (affine a b t) - potential a| ≤ t * |b - a| := by
  exact (potential_lipschitz _ _).trans_eq (affine_displacement a b ht)

noncomputable def cellDiscrete (g K h a b : ℝ) : ℝ :=
  g / (2 * h) * (b - a) ^ 2 + K * h * potential a

noncomputable def cellContinuum (g K h a b : ℝ) : ℝ :=
  h * ∫ t in (0 : ℝ)..1,
    g / 2 * ((b - a) / h) ^ 2 + K * potential (affine a b t)

theorem cell_elastic_exact {h : ℝ} (hh : h ≠ 0) (g a b : ℝ) :
    h * (∫ _t in (0 : ℝ)..1, g / 2 * ((b - a) / h) ^ 2) =
      g / (2 * h) * (b - a) ^ 2 := by
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  field_simp

theorem potential_cell_error (a b : ℝ) :
    |(∫ t in (0 : ℝ)..1, potential (affine a b t)) - potential a| ≤ |b - a| / 2 := by
  have hc : Continuous (fun t => potential (affine a b t)) := by
    unfold potential affine
    fun_prop
  have hd : Continuous (fun t => potential (affine a b t) - potential a) :=
    hc.sub continuous_const
  have he : (∫ t in (0 : ℝ)..1, potential (affine a b t)) - potential a =
      ∫ t in (0 : ℝ)..1, (potential (affine a b t) - potential a) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  rw [he]
  calc |∫ t in (0 : ℝ)..1, (potential (affine a b t) - potential a)| ≤
      ∫ t in (0 : ℝ)..1, |potential (affine a b t) - potential a| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, t * |b - a| := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hd.abs.intervalIntegrable 0 1)
        ((by fun_prop : Continuous (fun t : ℝ => t * |b - a|)).intervalIntegrable 0 1)
      intro t ht
      exact potential_affine_bound a b ht.1
    _ = |b - a| / 2 := by
      rw [intervalIntegral.integral_mul_const]
      norm_num
      ring

/-- Exact elastic matching and an explicit potential quadrature remainder. -/
theorem cell_error {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (g a b : ℝ) :
    |cellContinuum g K h a b - cellDiscrete g K h a b| ≤
      K * h * |b - a| / 2 := by
  have hc : Continuous (fun t => potential (affine a b t)) := by
    unfold potential affine
    fun_prop
  have he : cellContinuum g K h a b - cellDiscrete g K h a b =
      K * h * ((∫ t in (0 : ℝ)..1, potential (affine a b t)) - potential a) := by
    unfold cellContinuum cellDiscrete
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hc.const_mul K).intervalIntegrable 0 1),
      mul_add, cell_elastic_exact hh.ne', intervalIntegral.integral_const_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg hK hh.le)]
  have hb := mul_le_mul_of_nonneg_left (potential_cell_error a b) (mul_nonneg hK hh.le)
  nlinarith

/-- Nonuniform meshes: the total error is controlled by maximum spacing and
total variation. It remains valid for arbitrarily large individual phases. -/
theorem chain_error {n : ℕ} (g K mesh : ℝ) (h a b : Fin n → ℝ)
    (hK : 0 ≤ K) (hh : ∀ i, 0 < h i) (hm : ∀ i, h i ≤ mesh) :
    |(∑ i, cellContinuum g K (h i) (a i) (b i)) -
       (∑ i, cellDiscrete g K (h i) (a i) (b i))| ≤
      K * mesh * (∑ i, |b i - a i|) / 2 := by
  rw [← sum_sub_distrib]
  calc |∑ i, (cellContinuum g K (h i) (a i) (b i) -
        cellDiscrete g K (h i) (a i) (b i))| ≤
      ∑ i, |cellContinuum g K (h i) (a i) (b i) -
        cellDiscrete g K (h i) (a i) (b i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, K * mesh * |b i - a i| / 2 := by
      apply sum_le_sum
      intro i _
      refine (cell_error (hh i) hK g (a i) (b i)).trans ?_
      have hx := mul_le_mul_of_nonneg_right (hm i) (abs_nonneg (b i - a i))
      have hy := mul_le_mul_of_nonneg_left hx hK
      nlinarith
    _ = _ := by rw [← sum_div, ← mul_sum]

/-- The quantitative comparison yields energy convergence whenever the
mesh tends to zero and the compared family has a common variation bound. -/
theorem energy_convergence {Edis Econt mesh : ℕ → ℝ} {C : ℝ}
    (hm : Tendsto mesh atTop (𝓝 0))
    (herror : ∀ j, |Econt j - Edis j| ≤ C * mesh j) :
    Tendsto (fun j => Econt j - Edis j) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun j => ?_) (by simpa using hm.const_mul C)
  simpa only [Real.norm_eq_abs] using herror j

end YMEP.LatticeContinuum
