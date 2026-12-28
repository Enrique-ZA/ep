import YMEP.HelicityMass
import YMEP.StrandEquation
import YMEP.AlphaParams
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bare topological energy versus a binding correction

RSSET exact-invariant check: a lower bound calibrated to the bare integer
cannot simultaneously bound a dressed mass below that integer's line.
This does not invalidate the EP mass prescription. It identifies why the
helicity bound, if used, must concern the appropriate bare/effective energy.
Source structure: constrained-set distinction in Komendarczyk,
https://arxiv.org/abs/2001.04616 ; binding interpretation already in EP §4.8.
-/

namespace YMEP.HelicityCompatibility

/-- A negative correction which does not reverse the index lowers the mass. -/
theorem negative_shift_below_bare {m₀ N δ : ℝ} (hm : 0 < m₀)
    (hN : 0 < N) (hδ : δ < 0) (hpositive : 0 ≤ N + δ) :
    m₀ * |N + δ| < m₀ * |N| := by
  rw [abs_of_nonneg hpositive, abs_of_pos hN]
  exact mul_lt_mul_of_pos_left (by linarith) hm

/-- The existing pinned branch has this sign, using EP inputs rather than measured masses. -/
theorem up_offset_bounds : -5 < YMEP.StrandEq.deltaPNv 5 ∧
    YMEP.StrandEq.deltaPNv 5 < 0 := by
  have ha := YMEP.AlphaParams.alpha_bounds
  have ha0 : 0 < YMEP.AlphaParams.alpha := by linarith
  have hlow := YMEP.AlphaParams.deltaPN_gt
    (N := (5 : ℝ)) ha0 (by norm_num : (0 : ℝ) < 10)
  have hneg := YMEP.AlphaParams.deltaPN_neg
    ha0 (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 5)
  have hp := Real.pi_lt_four
  have hprod := mul_pos ha0 (show 0 < 4 - Real.pi by linarith)
  norm_num [YMEP.StrandEq.deltaPNv] at *
  constructor <;> nlinarith

theorem up_mass_below_bare {m₀ : ℝ} (hm : 0 < m₀) :
    YMEP.StrandEq.massV m₀ false 5 .fermion < 5 * m₀ := by
  rw [YMEP.StrandEq.mass_up_quark]
  have h := negative_shift_below_bare hm (by norm_num : (0 : ℝ) < 5)
    up_offset_bounds.2 (by linarith [up_offset_bounds.1])
  norm_num at h
  simpa [mul_comm] using h

/-- These four identifications cannot all be imposed on the full corrected mass. -/
theorem no_unshifted_bound_for_up {m₀ A Φ c H E : ℝ} (hm : 0 < m₀)
    (hH : H = Φ ^ 2 * 5) (hE : A * |H| ≤ E)
    (hscale : YMEP.HelicityMass.massQuantum A Φ c = m₀)
    (hrest : E / c ^ 2 = YMEP.StrandEq.massV m₀ false 5 .fermion) : False := by
  have hb := YMEP.HelicityMass.mass_bound (c := c) hH hE
  rw [hscale, hrest] at hb
  norm_num at hb
  have hu := up_mass_below_bare hm
  nlinarith

/-- Keeping a binding contribution explicit transports the bare bound correctly. -/
theorem bound_with_binding {m₀ N Ebare V Etotal c : ℝ}
    (hb : m₀ * |N| ≤ Ebare / c ^ 2) (hE : Etotal = Ebare + V) :
    m₀ * |N| + V / c ^ 2 ≤ Etotal / c ^ 2 := by
  rw [hE, add_div]
  linarith

/-- The dimensionless correction is an energy shift on a branch with positive signed index.
Deriving the binding energy remains separate from this conversion identity. -/
theorem mass_from_binding {m₀ N δ V c : ℝ} (hc : c ≠ 0)
    (hindex : 0 ≤ N + δ) (hV : V = m₀ * c ^ 2 * δ) :
    m₀ * N + V / c ^ 2 = YMEP.Strand.strandMass m₀ N δ := by
  rw [hV]
  unfold YMEP.Strand.strandMass
  rw [abs_of_nonneg hindex]
  field_simp

end YMEP.HelicityCompatibility
