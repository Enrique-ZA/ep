import YMEP.LatticeContinuum

/-!
# Energy-derived variation control for the full nonlinear strand lattice

RSSET retrieval: Süli's finite-element notes (already cited in
LatticeContinuum) and Herrmann et al., Discrete Total Variation with Finite
Elements and Applications to Imaging, https://arxiv.org/abs/1804.07477 .
Cargo: variation of affine fields and the weighted Cauchy–Schwarz/Engel
inequality. No image data, different potential or magnitudes are imported.
The action remains cellDiscrete, with its full cosine substrate. A uniform
energy bound now supplies the variation bound needed by the earlier
interpolation theorem; that condition is no longer an independent premise.
-/

namespace YMEP.LatticeCoercivity

open Real Finset Filter
open scoped Topology

noncomputable def meshLength {n : ℕ} (h : Fin n → ℝ) : ℝ := ∑ i, h i
noncomputable def variation {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, |b i - a i|
noncomputable def gradientSum {n : ℕ} (h a b : Fin n → ℝ) : ℝ :=
  ∑ i, (b i - a i) ^ 2 / h i
noncomputable def discreteEnergy {n : ℕ} (g K : ℝ) (h a b : Fin n → ℝ) : ℝ :=
  ∑ i, YMEP.LatticeContinuum.cellDiscrete g K (h i) (a i) (b i)

theorem meshLength_nonneg {n : ℕ} (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) :
    0 ≤ meshLength h := sum_nonneg fun i _ => hh i

theorem gradientSum_nonneg {n : ℕ} (h a b : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    0 ≤ gradientSum h a b := by
  exact sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hh i).le

/-- Weighted Cauchy–Schwarz with the actual nonuniform cell widths. -/
theorem variation_sq_bound {n : ℕ} (h a b : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    variation a b ^ 2 ≤ meshLength h * gradientSum h a b := by
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (s := univ)
    (r := fun i => |b i - a i|) (f := h) (g := fun i => (b i - a i) ^ 2 / h i)
    (fun i _ => (hh i).le) (fun i _ => div_nonneg (sq_nonneg _) (hh i).le)
    (fun i _ => by rw [sq_abs]; rw [mul_div_cancel₀ _ (hh i).ne'])
  exact hCS

theorem elastic_le_energy {n : ℕ} {g K : ℝ} (h a b : Fin n → ℝ)
    (hK : 0 ≤ K) (hh : ∀ i, 0 < h i) :
    g / 2 * gradientSum h a b ≤ discreteEnergy g K h a b := by
  unfold gradientSum discreteEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hp := mul_nonneg (mul_nonneg hK (hh i).le) (YMEP.LatticeContinuum.potential_nonneg (a i))
  have he : g / 2 * ((b i - a i) ^ 2 / h i) =
      g / (2 * h i) * (b i - a i) ^ 2 := by field_simp
  rw [he]
  exact le_add_of_nonneg_right hp

theorem energy_nonneg {n : ℕ} {g K : ℝ} (h a b : Fin n → ℝ)
    (hg : 0 ≤ g) (hK : 0 ≤ K) (hh : ∀ i, 0 < h i) :
    0 ≤ discreteEnergy g K h a b := by
  exact (mul_nonneg (div_nonneg hg (by norm_num)) (gradientSum_nonneg h a b hh)).trans
    (elastic_le_energy h a b hK hh)

theorem gradientSum_energy_bound {n : ℕ} {g K : ℝ} (h a b : Fin n → ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hh : ∀ i, 0 < h i) :
    gradientSum h a b ≤ 2 * discreteEnergy g K h a b / g := by
  apply (le_div_iff₀ hg).2
  have hE := elastic_le_energy (g := g) h a b hK hh
  nlinarith

theorem variation_energy_bound {n : ℕ} {g K L B : ℝ} (h a b : Fin n → ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hh : ∀ i, 0 < h i)
    (hL : meshLength h ≤ L) (hB : discreteEnergy g K h a b ≤ B) :
    variation a b ≤ sqrt (2 * L * B / g) := by
  have hE0 := energy_nonneg h a b hg.le hK hh
  have hB0 : 0 ≤ B := hE0.trans hB
  have hLen0 := meshLength_nonneg h (fun i => (hh i).le)
  have hgrad := gradientSum_energy_bound h a b hg hK hh
  have he : 2 * discreteEnergy g K h a b / g ≤ 2 * B / g := by gcongr
  have hv := (variation_sq_bound h a b hh).trans
    (mul_le_mul hL (hgrad.trans he) (gradientSum_nonneg h a b hh) (hLen0.trans hL))
  apply Real.le_sqrt_of_sq_le
  convert hv using 1; ring

/-- The full cosine-potential consistency error follows from the energy
bound itself, on nonuniform meshes with fixed length and mesh maximum. -/
theorem chain_error_energy_bound {n : ℕ} {g K L B mesh : ℝ} (h a b : Fin n → ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hh : ∀ i, 0 < h i)
    (hm0 : 0 ≤ mesh) (hm : ∀ i, h i ≤ mesh)
    (hL : meshLength h ≤ L) (hB : discreteEnergy g K h a b ≤ B) :
    |(∑ i, YMEP.LatticeContinuum.cellContinuum g K (h i) (a i) (b i)) -
       discreteEnergy g K h a b| ≤ K * mesh * sqrt (2 * L * B / g) / 2 := by
  refine (YMEP.LatticeContinuum.chain_error g K mesh h a b hK hh hm).trans ?_
  have hv := variation_energy_bound h a b hg hK hh hL hB
  have he := mul_le_mul_of_nonneg_left hv (mul_nonneg hK hm0)
  change K * mesh * variation a b / 2 ≤ _
  linarith

/-- The number and widths of cells may vary with the refinement index. -/
theorem energy_convergence {g K L B : ℝ} (n : ℕ → ℕ)
    (h a b : (j : ℕ) → Fin (n j) → ℝ) (mesh : ℕ → ℝ)
    (hg : 0 < g) (hK : 0 ≤ K)
    (hh : ∀ j i, 0 < h j i) (hm0 : ∀ j, 0 ≤ mesh j)
    (hm : ∀ j i, h j i ≤ mesh j)
    (hL : ∀ j, meshLength (h j) ≤ L)
    (hB : ∀ j, discreteEnergy g K (h j) (a j) (b j) ≤ B)
    (ht : Tendsto mesh atTop (𝓝 0)) :
    Tendsto (fun j => (∑ i, YMEP.LatticeContinuum.cellContinuum g K (h j i) (a j i) (b j i)) -
      discreteEnergy g K (h j) (a j) (b j)) atTop (𝓝 0) := by
  apply YMEP.LatticeContinuum.energy_convergence ht
    (C := K * sqrt (2 * L * B / g) / 2)
  intro j
  have he := chain_error_energy_bound (h j) (a j) (b j) hg hK (hh j) (hm0 j) (hm j) (hL j) (hB j)
  convert he using 1; ring

end YMEP.LatticeCoercivity
