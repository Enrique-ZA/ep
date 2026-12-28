import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import YMEP.PDGInputs

/-!
# YMEP.TopologicalDefect — `particle_topological_defect_analysis.py`, `_v2.py`, `_v2a.py`

* v1: `g_p = ħc/m₀²`, `r_c = 2 g_p N/c²`, `V_p = 2 g_p N/(c r)`, `κ_p = 4π g_p m/c`.
* v2: `g_p(N) = ħc/(2N²m₀)`, `κ_p = 4π g_p N/c`, plus `N = pq` (torus knot) and `Lk = Tw + Wr`.
* v2a: v2 with the field-energy section removed.

Statements proved: `v1_m0_gp_inverse`; `core_speed` (`V_p(r_c) = c`); `v1_circulation_ratio` (`κ/κ₀ = N`);
`v2_core_is_compton` (`r_c = ħ/(m c)`); `v2_core_speed`; `v2_circulation` (`= 2πħ/(N m₀)`);
`circulation_mass_form_v2gp` (`4π g_p(N)(N m₀)/c = 2πħ/N`); `v2_circulation_ratio` (`κ/κ₀ = 1/N`);
`dim_gp_v1` (= dim G), `dim_gp_v2`, `dim_field_v1` (= mass), `dim_field_v2` (dimensionless);
`every_N_is_coprime_product`; `selfLinking_trefoil`; `N_muon_bounds`, `N_tau_bounds`.
-/

namespace YMEP.TopologicalDefect

variable {ħ c : ℝ}

/-! ## v1 equations -/

/-- v1 `compute_gp_from_m0`: `g_p = ħc/m₀²`. -/
noncomputable def gp₁ (ħ c m₀ : ℝ) : ℝ := ħ * c / m₀ ^ 2
/-- v1 `compute_m0_from_gp`: `m₀ = √(ħc/g_p)`. -/
noncomputable def m0₁ (ħ c gp : ℝ) : ℝ := Real.sqrt (ħ * c / gp)
/-- `r_c = 2 g_p N / c²` (both versions). -/
noncomputable def coreRadius (c gp N : ℝ) : ℝ := 2 * gp * N / c ^ 2
/-- `V_p(r) = 2 g_p N / (c r)` (both versions). -/
noncomputable def phaseSpeed (c gp N r : ℝ) : ℝ := 2 * gp * N / (c * r)
/-- `κ_p = 4π g_p m / c`. -/
noncomputable def circulation (c gp m : ℝ) : ℝ := 4 * Real.pi * gp * m / c

theorem v1_m0_gp_inverse (hħ : 0 < ħ) (hc : 0 < c) {m₀ : ℝ} (hm : 0 < m₀) :
    m0₁ ħ c (gp₁ ħ c m₀) = m₀ := by
  unfold m0₁ gp₁
  have : ħ * c / (ħ * c / m₀ ^ 2) = m₀ ^ 2 := by field_simp
  rw [this, Real.sqrt_sq hm.le]

/-- `V_p(r_c) = c`: the "horizon" definition of `r_c`, for any `g_p, N > 0`. -/
theorem core_speed (hc : c ≠ 0) {gp N : ℝ} (hgp : gp ≠ 0) (hN : N ≠ 0) :
    phaseSpeed c gp N (coreRadius c gp N) = c := by
  unfold phaseSpeed coreRadius
  field_simp

/-- v1: `κ_p / κ_p0 = N` when `m = N m₀` and `g_p` is universal. -/
theorem v1_circulation_ratio (hc : c ≠ 0) {gp m₀ N : ℝ} (hgp : gp ≠ 0) (hm : m₀ ≠ 0) :
    circulation c gp (N * m₀) / circulation c gp m₀ = N := by
  unfold circulation
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ## v2 equations: `g_p(N) = ħc / (2 N² m₀)` -/

noncomputable def gp₂ (ħ c m₀ N : ℝ) : ℝ := ħ * c / (2 * N ^ 2 * m₀)

/-- `r_c = 2 g_p N/c² = ħ/(N m₀ c) = ħ/(m c)`: Compton radius. -/
theorem v2_core_is_compton (hc : c ≠ 0) {m₀ N : ℝ} (hħ : ħ ≠ 0) (hm : m₀ ≠ 0) (hN : N ≠ 0) :
    coreRadius c (gp₂ ħ c m₀ N) N = ħ / ((N * m₀) * c) := by
  unfold coreRadius gp₂
  field_simp

theorem v2_core_speed (hc : c ≠ 0) {m₀ N : ℝ} (hħ : ħ ≠ 0) (hm : m₀ ≠ 0) (hN : N ≠ 0) :
    phaseSpeed c (gp₂ ħ c m₀ N) N (coreRadius c (gp₂ ħ c m₀ N) N) = c := by
  apply core_speed hc _ hN
  unfold gp₂
  positivity

/-- v2 docstring: `κ_p = 4π g_p N / c` — with the *dimensionless* `N`, not the mass `m` that v1 used
    (`circulation` above); with the v2 `g_p` (no mass in its units) only the `N` form has the
    dimension `L² T⁻¹`. -/
noncomputable def circulationN (c gp N : ℝ) : ℝ := 4 * Real.pi * gp * N / c

/-- v2 `compute_circulation_direct`: `κ = 4π g_p(N) N/c = 2πħ/(N m₀) = 2πħ/m`. -/
theorem v2_circulation (hc : c ≠ 0) {m₀ N : ℝ} (hħ : ħ ≠ 0) (hm : m₀ ≠ 0) (hN : N ≠ 0) :
    circulationN c (gp₂ ħ c m₀ N) N = 2 * Real.pi * ħ / (N * m₀) := by
  unfold circulationN gp₂
  field_simp
  ring

/-- The v1 mass form `4π g_p m/c` with the v2 coupling: `4π g_p(N)(N m₀)/c = 2πħ/N`. -/
theorem circulation_mass_form_v2gp (hc : c ≠ 0) {m₀ N : ℝ} (hħ : ħ ≠ 0) (hm : m₀ ≠ 0) (hN : N ≠ 0) :
    circulation c (gp₂ ħ c m₀ N) (N * m₀) = 2 * Real.pi * ħ / N := by
  unfold circulation gp₂
  field_simp
  ring

/-- **v2: `κ_p/κ_p0 = 1/N`** (v2 prints this correctly), whereas v1 with universal `g_p` has `= N`:
    the circulation "quantisation" is reversed between versions. -/
theorem v2_circulation_ratio (hc : c ≠ 0) {m₀ N : ℝ} (hħ : ħ ≠ 0) (hm : m₀ ≠ 0) (hN : N ≠ 0) :
    circulationN c (gp₂ ħ c m₀ N) N / circulationN c (gp₂ ħ c m₀ 1) 1 = 1 / N := by
  rw [v2_circulation hc hħ hm hN, v2_circulation hc hħ hm one_ne_zero]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-! ## Dimensional bookkeeping (`v2a`'s removal note) -/

/-- Dimension as exponents of (mass, length, time). -/
abbrev Dim := ℤ × ℤ × ℤ

def dMass : Dim := (1, 0, 0)
def dLength : Dim := (0, 1, 0)
def dHbar : Dim := (1, 2, -1)
def dC : Dim := (0, 1, -1)
def dG : Dim := (-1, 3, -2)
def dNone : Dim := (0, 0, 0)

/-- v1 `g_p = ħc/m₀²` has the dimension of Newton's `G`. -/
theorem dim_gp_v1 : dHbar + dC - (dMass + dMass) = dG := by decide
/-- v2 `g_p = ħc/(2N²m₀)` has dimension `L³ T⁻²` (no mass). -/
theorem dim_gp_v2 : dHbar + dC - dMass = (0, 3, -2) := by decide
/-- v1: `(c²/g_p)·ξ` has dimension of mass — the formula can yield a mass. -/
theorem dim_field_v1 : (dC + dC) - dG + dLength = dMass := by decide
/-- v2: `(c²/g_p)·ξ` is dimensionless. -/
theorem dim_field_v2 : (dC + dC) - (0, 3, -2) + dLength = dNone := by decide

/-! ## Knot "derivation" of `N` (v2 `find_torus_knot_representations`) -/

/-- Every positive integer `n` is `p·q` with `gcd p q = 1` (take `p = 1`, `q = n`). -/
theorem every_N_is_coprime_product (n : ℕ) (_hn : 0 < n) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ p * q = n := ⟨1, n, Nat.coprime_one_left n, one_mul n⟩

/-- v2 `compute_self_linking_transversal`: `pq − p − q`. -/
def selfLinking (p q : ℤ) : ℤ := p * q - p - q

/-- Trefoil `(2,3)`: `N = 6`, self-linking `1`. -/
theorem selfLinking_trefoil : selfLinking 2 3 = 1 := by decide

/-! ## Winding numbers quoted in the v1 text -/

open YMEP.PDG

theorem N_muon_bounds : (206 : ℚ) < td_mu / td_e ∧ td_mu / td_e < 207 := by
  norm_num [td_mu, td_e]

theorem N_tau_bounds : (3477 : ℚ) < td_tau / td_e ∧ td_tau / td_e < 3478 := by
  norm_num [td_tau, td_e]

end YMEP.TopologicalDefect
