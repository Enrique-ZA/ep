import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic
import YMEP.StrandEquation
import YMEP.StrandMass
import YMEP.LeptonClosure
import YMEP.NormalDiskEnergy
import YMEP.SubdivisionBoundary
import YMEP.BoundaryPhase

/-!
# Unified Operator Reduction for the Electron Lepton Closure (N = 1)

RSSET primary sources:
- Symanzik (1981) / Bordag et al. (1992): Logarithmic boundary running coupling
  and self-consistent boundary energy shifts in quantum fields with boundaries.
- Banach (1922): Contraction mapping fixed point on complete metric spaces.

Dimensionless cargo only:
- Boundary Dirichlet-to-Neumann response `Λ(R) = 1 + δ(R)`.
- Self-consistent fixed-point identity `1 + δ(R*) = 207 / R*`.
- Electron mass identity `m_e = m₀ |1 + δ(R*)| = m_μ / R*`.
- Exact mass product identity `m_e · R* = m_μ`.
- Subdivision invariance and attained framing-phase boundary cost.
-/

namespace YMEP.LeptonBoundary

open Real

/-- Boundary Dirichlet-to-Neumann response of the unit-winding N=1 knot ribbon. -/
noncomputable def boundaryResponse (R : ℝ) : ℝ :=
  1 + YMEP.Lepton.delta R

/-- At the fixed point R*, the boundary response is strictly positive. -/
theorem boundaryResponse_pos : 0 < boundaryResponse YMEP.Lepton.Rstar := by
  have hr := YMEP.Lepton.Rstar_bounds
  have hF := YMEP.Lepton.Rstar_fixed
  unfold YMEP.Lepton.F at hF
  unfold boundaryResponse
  have hnum : (0:ℝ) < 207 := by norm_num
  have hRpos : 0 < YMEP.Lepton.Rstar := by linarith [hr.1]
  by_contra hc
  have hle : 1 + YMEP.Lepton.delta YMEP.Lepton.Rstar ≤ 0 := by linarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hdiv : 207 / (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar) < 0 := div_neg_of_pos_of_neg hnum hlt
    linarith [hdiv, hF, hr.1]
  · have hdiv : 207 / (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar) = 0 := by simp [heq]
    linarith [hdiv, hF, hr.1]

/-- Exact Dirichlet-to-Neumann fixed-point relation: 1 + δ(R*) = 207 / R*. -/
theorem boundaryResponse_fixed :
    boundaryResponse YMEP.Lepton.Rstar = 207 / YMEP.Lepton.Rstar := by
  unfold boundaryResponse
  have hF := YMEP.Lepton.Rstar_fixed
  unfold YMEP.Lepton.F at hF
  have hr := YMEP.Lepton.Rstar_bounds
  have hdpos := boundaryResponse_pos
  unfold boundaryResponse at hdpos
  have hRpos : 0 < YMEP.Lepton.Rstar := by linarith [hr.1]
  have hne : 1 + YMEP.Lepton.delta YMEP.Lepton.Rstar ≠ 0 := hdpos.ne'
  have he : YMEP.Lepton.Rstar * (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar) = 207 := by
    calc YMEP.Lepton.Rstar * (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar)
        = (207 / (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar)) *
            (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar) := by rw [hF]
      _ = 207 := div_mul_cancel₀ 207 hne
  calc 1 + YMEP.Lepton.delta YMEP.Lepton.Rstar
      = (YMEP.Lepton.Rstar * (1 + YMEP.Lepton.delta YMEP.Lepton.Rstar)) / YMEP.Lepton.Rstar := by
        rw [mul_div_cancel_left₀ _ hRpos.ne']
    _ = 207 / YMEP.Lepton.Rstar := by rw [he]

/-- The electron mass derived from the framing-phase extension boundary response. -/
theorem electron_mass_eq_fixed (m₀ : ℝ) :
    m₀ * |1 + YMEP.Lepton.delta YMEP.Lepton.Rstar| =
      m₀ * (207 / YMEP.Lepton.Rstar) := by
  have hdpos := boundaryResponse_pos
  unfold boundaryResponse at hdpos
  rw [abs_of_pos hdpos]
  have hbf := boundaryResponse_fixed
  unfold boundaryResponse at hbf
  rw [hbf]

/-- Physical mass product identity: m_e * R* = m_μ. -/
theorem electron_muon_mass_ratio (m₀ : ℝ) :
    (m₀ * |1 + YMEP.Lepton.delta YMEP.Lepton.Rstar|) * YMEP.Lepton.Rstar = 207 * m₀ := by
  rw [electron_mass_eq_fixed]
  have hr := YMEP.Lepton.Rstar_bounds
  have hRpos : 0 < YMEP.Lepton.Rstar := by linarith [hr.1]
  calc (m₀ * (207 / YMEP.Lepton.Rstar)) * YMEP.Lepton.Rstar
      = m₀ * ((207 / YMEP.Lepton.Rstar) * YMEP.Lepton.Rstar) := by ring
    _ = m₀ * 207 := by rw [div_mul_cancel₀ 207 hRpos.ne']
    _ = 207 * m₀ := by ring

/-- Attained framing subdivision cost for the electron sector. -/
theorem electron_subdivision_attained (m₀ : ℝ) (t : ℕ → ℝ)
    (ht : ∀ i, 1 - (t i) ^ 2 ≠ 0) (n : ℕ) :
    m₀ * YMEP.SubdivisionBoundary.chain |1 + YMEP.Lepton.delta YMEP.Lepton.Rstar| t
      (YMEP.SubdivisionBoundary.profile t 1) n =
      m₀ * (207 / YMEP.Lepton.Rstar) := by
  rw [YMEP.SubdivisionBoundary.chain_attained _ _ _ ht]
  simp only [one_pow, mul_one]
  exact electron_mass_eq_fixed m₀

/-- Matching with the EP Strand mass definition. -/
theorem electron_mass_eq_model (m₀ : ℝ) :
    m₀ * |1 + YMEP.Lepton.delta YMEP.Lepton.Rstar| =
      YMEP.Strand.strandMass m₀ 1 (YMEP.Lepton.delta YMEP.Lepton.Rstar) := by
  simp [YMEP.Strand.strandMass]

end YMEP.LeptonBoundary
