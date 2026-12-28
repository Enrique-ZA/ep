import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YMEP.PNBridge
import YMEP.SlipNumerics

/-!
# YMEP.BreitWigner — the δ-strength as a sum of unit partial half-widths

Statements proved: `bw_halfwidth_sum`, `bw_phase`, `deltaPN_eq_bw`,
`bw_additive_vs_single`, `Nc_units`.
-/

namespace YMEP.BW

open Real YMEP.PNBridge

/-- total half-width of `n` channels with partial half-widths `γ`. -/
def halfWidth {n : ℕ} (γ : Fin n → ℝ) : ℝ := ∑ c, γ c

theorem bw_halfwidth_sum (n : ℕ) : halfWidth (fun _ : Fin n => (1 : ℝ)) = n := by
  simp [halfWidth]

/-- Breit–Wigner phase for detuning `Δ > 0` of `n` unit channels: `δ = arctan(n/Δ)`. -/
noncomputable def bwPhase (n : ℕ) (Δ : ℝ) : ℝ := arctan (halfWidth (fun _ : Fin n => (1 : ℝ)) / Δ)

theorem bw_phase (n : ℕ) (Δ : ℝ) : bwPhase n Δ = arctan ((n : ℝ) / Δ) := by
  unfold bwPhase; rw [bw_halfwidth_sum]

/-- the model's `δ_PN` as the Breit–Wigner phase of `n` unit channels times `(2/π)`: `(m/π)` with `m = 2`. -/
theorem deltaPN_eq_bw (α : ℝ) (n : ℕ) (N : ℝ) (hN : N ≠ 0) :
    YMEP.AlphaParams.deltaPN α n N = -(1 + α * (n + π)) * ((2 / π) * bwPhase n N) := by
  rw [bw_phase, deltaPN_eq_ringSlip α n N hN]
  unfold ringSlip
  ring

/-- with that identification the number of units at a crossing is `10`. -/
theorem Nc_units : symUnitaryDim 4 = 10 := crossing_vertex_params

/-- widths add inside one resonance (`arctan` of the summed half-width); separate channels' phases adding is a different function.  At `n = 10`, `Δ = 5`
the two differ by more than `0.8` rad. -/
theorem bw_additive_vs_single : 0.8 < |arctan ((10 : ℝ) / 5) - 10 * arctan (1 / 5)| := by
  have h1 : arctan ((10 : ℝ) / 5) ≤ 1.1071487178 := by
    have : (10 : ℝ) / 5 = 2 := by norm_num
    rw [this]; have := YMEP.Slip.arctan_two_tight.2; linarith
  have h2 : 0.1973 ≤ arctan (1 / 5 : ℝ) := by
    have := (YMEP.Trig.arctan_enc (x := 1 / 5) (by norm_num) (by norm_num) 2).1
    simp only [YMEP.Trig.atanS, Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this
    linarith
  rw [abs_sub_comm]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith

/-! ## The strength of a crossing vertex, defined by its independent parameters

A 4-valent crossing has a time-reversal-invariant (symmetric) scattering matrix; its independent real entries are the pairs `p.1 ≤ p.2` of `Fin 4 × Fin 4`
(`PNBridge.sym4_entries`: `card = 10`).  Each independent entry is one coupling unit (partial half-width `1`, "ideal coupling" of the retrieved
Mahaux–Weidenmüller form).  The strength of the vertex is then the Breit–Wigner total half-width `Σ γ`, and everything below is computed in Lean from that definition. -/

/-- the independent real parameters of a symmetric `4 × 4` vertex matrix. -/
abbrev VertexParam : Type := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

/-- unit partial half-width per independent vertex parameter. -/
def unitWidth : VertexParam → ℝ := fun _ => 1

instance : Fintype VertexParam := inferInstance

/-- strength of a crossing vertex = total half-width = number of independent parameters. -/
noncomputable def vertexStrength : ℝ := ∑ c : VertexParam, unitWidth c

theorem vertexStrength_eq_card : vertexStrength = Fintype.card VertexParam := by
  simp [vertexStrength, unitWidth]

theorem card_vertexParam : Fintype.card VertexParam = 10 := by
  have h := sym4_entries
  rw [Fintype.card_subtype]
  simpa using h

/-- **the δ-strength is `N_c`**: `κ/2 = vertexStrength = 10 = N_c`. -/
theorem vertexStrength_eq_Nc : vertexStrength = 10 := by
  rw [vertexStrength_eq_card, card_vertexParam]; norm_num

/-- the slip function with the vertex strength computed in Lean:
`δ_PN(N) = −(2/π) arctan(vertexStrength / N) · (1 + α(vertexStrength + π))` (the model's formula with `N_c = 10`). -/
theorem deltaPN_vertex (α N : ℝ) (_hN : N ≠ 0) :
    -(2 / π) * arctan (vertexStrength / N) * (1 + α * (vertexStrength + π)) =
      YMEP.AlphaParams.deltaPN α 10 N := by
  rw [vertexStrength_eq_Nc]
  unfold YMEP.AlphaParams.deltaPN
  ring

/-- same strength, same value as the conformal-algebra count: strength = `dim so(4,1)`. -/
theorem vertexStrength_eq_conformal : vertexStrength = (YMEP.M0.conformalDim 3 : ℝ) := by
  rw [vertexStrength_eq_Nc]
  have : YMEP.M0.conformalDim 3 = 10 := by decide
  rw [this]; norm_num

end YMEP.BW
