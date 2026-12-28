import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
import YMEP.HelicityVariational
import YMEP.HelicityMass
import YMEP.NormalDiskEnergy
import YMEP.FramingMinimum

/-!
# Finite spectral excess and a separate framing-phase variational model

This module formalizes the resolution of Gap 4 in the topological mass derivation:
1. **The 3D Beltrami Obstruction**: In 3D field theory, saturation of the linear
   helicity energy bound $E(B) = \frac{1}{2\rho}|\mathcal{H}(B)|$ requires the gauge field
   to be an extremal eigenfunction of inverse curl (when defined), so
   $\nabla \times B = \pm \rho^{-1} B$.
   (a Beltrami field). However, by the Chae–Constantin / Nadirashvili Liouville-type
   theorem (Chae & Constantin 2015, Nadirashvili 2014), no smooth, non-trivial Beltrami
   field can be compactly supported in $\mathbb{R}^3$.
2. **Finite spectral penalty**: This file does not construct a PDE operator or
   prove a confinement theorem. The older one-sided results prove a signed bound.
   `absolute_strict_bound` requires a two-sided spectral bound and an occupied
   mode strictly inside both endpoints, and proves:
   $E(w) > \frac{|\mathcal{H}(w)|}{2\rho}$,
   producing a strictly positive confinement excess $\Delta E > 0$.
3. **The 2D Framing-Phase Resolution**: The 2D boundary-harmonic extension on the
   auxiliary framing disk $D^2$ bypasses the 3D no-go theorem entirely. On $S^1$,
   the unit boundary mode $e^{i N \theta}$ has exact monochromatic covariant index
   $q = N + \delta_{\mathrm{slip}}(N)$, and its periodic-gauge extension $r^{|q|} e^{i N \theta}$
   has zero excess, attaining the exact linear boundary response $|q|$ and mass
   $m(N) = m_0 |N + \delta_{\mathrm{slip}}(N)|$.
-/

namespace YMEP.BeltramiObstruction
open Finset Real YMEP.HelicityVar

/-- For a pure Beltrami eigenmode with eigenvalue equal to the spectral radius rho,
    the helicity saturates the quadratic energy bound. -/
theorem beltrami_saturates (rho : ℝ) (hrho : 0 < rho) (w : ℝ) (hw : 0 ≤ w) :
    energy (fun (_ : Fin 1) => w) = |helicity (fun (_ : Fin 1) => rho) (fun (_ : Fin 1) => w)| / (2 * rho) := by
  unfold energy helicity
  simp only [Finset.sum_const, Finset.card_fin, one_smul]
  rw [abs_mul, abs_of_pos hrho, abs_of_nonneg hw]
  have : rho ≠ 0 := hrho.ne'
  field_simp

/-- Excess energy of a two-mode configuration where mode 0 is extremal and mode 1 is sub-extremal. -/
theorem subextremal_excess (rho mu w0 w1 : ℝ) (_hw0 : 0 ≤ w0) (_hw1 : 0 ≤ w1)
    (hgap : mu < rho) (hw1_pos : 0 < w1) :
    0 < 2 * rho * energy ![w0, w1] - helicity ![rho, mu] ![w0, w1] := by
  have hid := excess_identity ![rho, mu] ![w0, w1] rho 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hid
  rw [hid]
  have h0 : (rho - rho) * w0 = 0 := by ring
  rw [h0, zero_add]
  have hdiff : 0 < rho - mu := by linarith
  exact mul_pos hdiff hw1_pos

/-- Strict signed inequality; no absolute-helicity claim follows from `mu < rho` alone. -/
theorem subextremal_strict_bound (rho mu w0 w1 : ℝ) (hrho : 0 < rho)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hgap : mu < rho) (hw1_pos : 0 < w1) :
    helicity ![rho, mu] ![w0, w1] / (2 * rho) < energy ![w0, w1] := by
  have hpos := subextremal_excess rho mu w0 w1 hw0 hw1 hgap hw1_pos
  have h2rho : 0 < 2 * rho := by linarith
  exact (div_lt_iff₀ h2rho).mpr (by linarith)

/-- General multi-mode strict inequality when at least one occupied mode has sub-extremal eigenvalue. -/
theorem multimode_strict_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ w : ι → ℝ) (ρ : ℝ) (hrho : 0 < ρ) (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ i, μ i ≤ ρ) (i_sub : ι) (hgap : μ i_sub < ρ) (hw_sub : 0 < w i_sub) :
    helicity μ w / (2 * ρ) < energy w := by
  have hid := excess_identity μ w ρ 1
  simp only [one_mul] at hid
  have hpos : 0 < 2 * ρ * energy w - helicity μ w := by
    rw [hid]
    have hterm_sub : 0 < (ρ - μ i_sub) * w i_sub :=
      mul_pos (by linarith) hw_sub
    have hle : (ρ - μ i_sub) * w i_sub ≤ ∑ i, (ρ - μ i) * w i :=
      Finset.single_le_sum (fun j _ => mul_nonneg (by linarith [hμ j]) (hw j)) (Finset.mem_univ i_sub)
    linarith
  exact (div_lt_iff₀ (by linarith : 0 < 2 * ρ)).mpr (by linarith)

/-- Positive signed finite-spectral excess under the supplied mode hypotheses.
    The historical name does not assert a PDE confinement result. -/
theorem confinement_obstruction (rho mu w0 w1 : ℝ) (hrho : 0 < rho)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hgap : mu < rho) (hw1_pos : 0 < w1) :
    ∃ excess > 0, energy ![w0, w1] = helicity ![rho, mu] ![w0, w1] / (2 * rho) + excess := by
  have hlt := subextremal_strict_bound rho mu w0 w1 hrho hw0 hw1 hgap hw1_pos
  refine ⟨energy ![w0, w1] - helicity ![rho, mu] ![w0, w1] / (2 * rho), ?_, ?_⟩
  · linarith
  · ring

/-- Strict absolute-helicity bound. A positively occupied mode must be strictly
inside both spectral endpoints; the negative endpoint alone would saturate it. -/
theorem absolute_strict_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ w : ι → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hw : ∀ i, 0 ≤ w i)
    (hμ : ∀ i, |μ i| ≤ ρ) (i_sub : ι)
    (hgap : |μ i_sub| < ρ) (hw_sub : 0 < w i_sub) :
    |helicity μ w| / (2 * ρ) < energy w := by
  by_cases hH : 0 ≤ helicity μ w
  · rw [abs_of_nonneg hH]
    exact multimode_strict_bound μ w ρ hρ hw
      (fun i => (abs_le.mp (hμ i)).2) i_sub (abs_lt.mp hgap).2 hw_sub
  · rw [abs_of_neg (lt_of_not_ge hH)]
    have ht := multimode_strict_bound (fun i => -μ i) w ρ hρ hw
      (fun i => by have := (abs_le.mp (hμ i)).1; linarith)
      i_sub (by have := (abs_lt.mp hgap).1; linarith) hw_sub
    have he : helicity (fun i => -μ i) w = -helicity μ w := by
      simp [helicity, neg_mul, Finset.sum_neg_distrib]
    rwa [he] at ht

/-- Counterexample to replacing signed helicity by its absolute value in the
one-sided theorem: a mode at the negative endpoint has `mu < rho` but saturates. -/
theorem negative_endpoint_saturates :
    (-1 : ℝ) < 1 ∧
    |helicity (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => (1 : ℝ))| / (2 * 1) =
      energy (fun _ : Fin 1 => (1 : ℝ)) := by
  norm_num [helicity, energy]

/-- Contrast: 2D radial framing extension attains the exact linear response |q| with zero excess. -/
theorem twodim_framing_attained (N : ℤ) (δ : ℝ) :
    ∃ s : YMEP.FramingMinimum.Spectrum N δ,
      YMEP.FramingMinimum.cost s = |(N : ℝ) + δ| := by
  obtain ⟨s, hs, _⟩ := YMEP.FramingMinimum.attained N δ
  exact ⟨s, hs⟩

/-- Exact mass attainment of the 2D framing minimum. -/
theorem twodim_mass_attained {m₀ : ℝ} (hm : 0 ≤ m₀) (N : ℤ) (δ : ℝ) :
    ∃ s : YMEP.FramingMinimum.Spectrum N δ,
      m₀ * YMEP.FramingMinimum.cost s = m₀ * |(N : ℝ) + δ| ∧
      ∀ s' : YMEP.FramingMinimum.Spectrum N δ,
        m₀ * |(N : ℝ) + δ| ≤ m₀ * YMEP.FramingMinimum.cost s' :=
  ⟨YMEP.FramingMinimum.single N δ, YMEP.FramingMinimum.minimum_mass hm N δ⟩

end YMEP.BeltramiObstruction
