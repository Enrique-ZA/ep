import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# YMEP.PhaseSlip — the δ-slip offsets of `particle_phys2 … particle_phys11`

`m_pred = m₀ |N_locked + δ|`, `m₀ = m_μ/207`, with δ = vertex + Friedel + sector
(vertex `(ν/π)[N arctan(C/N) − 207 arctan(C/207)]`, Friedel `A[sin(k_F N+φ) − sin(k_F·207+φ)]`,
v5+: `C = π/(2nξ)`, `ν = nξ`, `A = (1/ξ)(m_e/m_μ)√(3/4)`; electron `(α/2π)(1 − ξ ln(m_μ/m_e))`).

Statements proved: `deltaVertex_anchor`, `deltaFriedel_anchor` (zero at `N = 207`); `nuC_eq`
(`ν C = π/2`); `abs_deltaVertex_le` (`≤ 1/2`); `abs_deltaFriedel_le` (`≤ 2A`); `A_friedel_bounds`
(`0.58 < A < 0.6` at `ξ = 0.0071`); `delta_sector_boson_bounds`; `abs_deltaSlip_le` (`≤ 2`);
`mirror_mass`; `xi_solution` (solution of the electron equation for ξ).
-/

namespace YMEP.PhaseSlip

open Real

/-! ## Vertex term (Kottos–Smilansky, v3–v11) -/

theorem arctan_le_self {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  have h0 : 0 ≤ arctan x := arctan_nonneg.mpr hx
  have h1 : arctan x < π / 2 := arctan_lt_pi_div_two x
  have := le_tan h0 h1
  rwa [tan_arctan] at this

/-- `f(N) = N·arctan(C/N)`. -/
noncomputable def fN (C N : ℝ) : ℝ := N * arctan (C / N)

theorem fN_nonneg {C N : ℝ} (hC : 0 ≤ C) (hN : 0 < N) : 0 ≤ fN C N :=
  mul_nonneg hN.le (arctan_nonneg.mpr (div_nonneg hC hN.le))

theorem fN_le {C N : ℝ} (hC : 0 ≤ C) (hN : 0 < N) : fN C N ≤ C := by
  unfold fN
  have h := arctan_le_self (div_nonneg hC hN.le)
  calc N * arctan (C / N) ≤ N * (C / N) := mul_le_mul_of_nonneg_left h hN.le
    _ = C := by field_simp

/-- v3–v11 `delta_vertex`, anchored at `N_μ = 207`. -/
noncomputable def deltaVertex (ν C N : ℝ) : ℝ := (ν / π) * (fN C N - fN C 207)

theorem deltaVertex_anchor (ν C : ℝ) : deltaVertex ν C 207 = 0 := by
  simp [deltaVertex]

/-- v5/v6 relations: `C = π/(2 n ξ)`, `ν = n ξ`. -/
noncomputable def Cv (n ξ : ℝ) : ℝ := π / (2 * n * ξ)
def nu (n ξ : ℝ) : ℝ := n * ξ

theorem nuC_eq {n ξ : ℝ} (hn : 0 < n) (hξ : 0 < ξ) : nu n ξ * Cv n ξ = π / 2 := by
  unfold nu Cv; field_simp

theorem abs_deltaVertex_le {n ξ : ℝ} (hn : 0 < n) (hξ : 0 < ξ) {N : ℝ} (hN : 0 < N) :
    |deltaVertex (nu n ξ) (Cv n ξ) N| ≤ 1 / 2 := by
  have hC : 0 ≤ Cv n ξ := by unfold Cv; positivity
  have hν : 0 < nu n ξ := by unfold nu; positivity
  have h1 := fN_nonneg hC hN
  have h2 := fN_le hC hN
  have h3 := fN_nonneg hC (show (0:ℝ) < 207 by norm_num)
  have h4 := fN_le hC (show (0:ℝ) < 207 by norm_num)
  have hdiff : |fN (Cv n ξ) N - fN (Cv n ξ) 207| ≤ Cv n ξ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  unfold deltaVertex
  rw [abs_mul, abs_of_pos (div_pos hν pi_pos)]
  calc nu n ξ / π * |fN (Cv n ξ) N - fN (Cv n ξ) 207|
      ≤ nu n ξ / π * Cv n ξ := mul_le_mul_of_nonneg_left hdiff (div_pos hν pi_pos).le
    _ = (nu n ξ * Cv n ξ) / π := by ring
    _ = 1 / 2 := by rw [nuC_eq hn hξ]; field_simp

/-! ## Friedel / RKKY term (v4–v11) -/

/-- `delta_friedel`: `A [sin(k_F N + φ) − sin(k_F·207 + φ)]`. -/
noncomputable def deltaFriedel (A kF φ N : ℝ) : ℝ := A * (sin (kF * N + φ) - sin (kF * 207 + φ))

theorem deltaFriedel_anchor (A kF φ : ℝ) : deltaFriedel A kF φ 207 = 0 := by
  simp [deltaFriedel]

theorem abs_deltaFriedel_le {A : ℝ} (hA : 0 ≤ A) (kF φ N : ℝ) :
    |deltaFriedel A kF φ N| ≤ 2 * A := by
  unfold deltaFriedel
  rw [abs_mul, abs_of_nonneg hA]
  have h1 := sin_le_one (kF * N + φ)
  have h2 := neg_one_le_sin (kF * N + φ)
  have h3 := sin_le_one (kF * 207 + φ)
  have h4 := neg_one_le_sin (kF * 207 + φ)
  have : |sin (kF * N + φ) - sin (kF * 207 + φ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- v5+ amplitude `A = (1/ξ)(m_e/m_μ)√(3/4)` with `ξ = 0.0071` and `r = m_e/m_μ`. -/
noncomputable def AFriedel (ξ r : ℝ) : ℝ := (1 / ξ) * r * sqrt (3 / 4)

/-- With `ξ = 0.0071` and `m_e/m_μ ∈ (0.00483, 0.00484)`: `0.58 < A < 0.6`. -/
theorem A_friedel_bounds {r : ℝ} (hr1 : 0.00483 < r) (hr2 : r < 0.00484) :
    0.58 < AFriedel 0.0071 r ∧ AFriedel 0.0071 r < 0.6 := by
  have hs1 : (0.86 : ℝ) < sqrt (3 / 4) := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have hs2 : sqrt (3 / 4) < (0.87 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold AFriedel
  constructor <;> nlinarith [mul_pos (show (0:ℝ) < 1 / 0.0071 by norm_num) (show (0:ℝ) < r by linarith)]

/-! ## Sector term (bosons) -/

theorem delta_sector_boson_bounds :
    -0.12 < (-0.75 : ℝ) / (2 * π) ∧ (-0.75 : ℝ) / (2 * π) < -0.119 := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Total offset is always bounded by 2 -/

/-- `δ_slip = δ_vertex + δ_friedel + δ_sector` (v5–v11, non-electron). -/
noncomputable def deltaSlip (n ξ A kF φ sector N : ℝ) : ℝ :=
  deltaVertex (nu n ξ) (Cv n ξ) N + deltaFriedel A kF φ N + sector

theorem abs_deltaSlip_le {n ξ A kF φ sector N : ℝ} (hn : 0 < n) (hξ : 0 < ξ) (hN : 0 < N)
    (hA : 0 ≤ A) (hA' : A < 0.6) (hs : |sector| ≤ 0.12) :
    |deltaSlip n ξ A kF φ sector N| ≤ 2 := by
  have h1 := abs_deltaVertex_le hn hξ hN
  have h2 := abs_deltaFriedel_le hA kF φ N
  unfold deltaSlip
  calc |deltaVertex (nu n ξ) (Cv n ξ) N + deltaFriedel A kF φ N + sector|
      ≤ |deltaVertex (nu n ξ) (Cv n ξ) N + deltaFriedel A kF φ N| + |sector| := abs_add_le _ _
    _ ≤ (|deltaVertex (nu n ξ) (Cv n ξ) N| + |deltaFriedel A kF φ N|) + |sector| := by
        gcongr; exact abs_add_le _ _
    _ ≤ 2 := by linarith

/-! ## Mirror law (v8–v9) and the electron -/

/-- `m₀|−(N+δ)| = m₀|N+δ|` (v8–v9 mirror law). -/
theorem mirror_mass (m0 N δ : ℝ) : m0 * |-(N + δ)| = m0 * |N + δ| := by
  rw [abs_neg]

/-- v6+ electron: `δ_QED(ξ) = (α/2π)(1 − ξ L)` with `L = ln(m_μ/m_e)`;
    `δ_QED(ξ) = δ ↔ ξ = (1 − 2πδ/α)/L`. -/
theorem xi_solution {α L δ ξ : ℝ} (hα : α ≠ 0) (hL : L ≠ 0) :
    (α / (2 * π)) * (1 - ξ * L) = δ ↔ ξ = (1 - 2 * π * δ / α) / L := by
  have hπ : π ≠ 0 := pi_ne_zero
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith [h]
  · intro h
    rw [h]
    field_simp
    ring

end YMEP.PhaseSlip
