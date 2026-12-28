import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import YMEP.CrystalParamsNumerics
import YMEP.M0FirstPrinciples
import YMEP.PhaseSlip
import YMEP.StrandMass
import YMEP.AlphaParams

/-!
# YMEP.StrandEquation — the strand equation `m(N) = m₀|N + δ_slip(N)|` as one definition (§5.1–5.3)

Statements proved:
`pnBarrier0_pos`, `pnBarrier0_gt_exp`, `peierlsProfile_neg`, `peierlsProfile_mem`, `peierlsProfile_strictMono`, `deltaPN_eq_profile`; and: `mass_breather`; `mass_electron`; `mass_up_quark`; `delta_muon_zero`; `locked_le_ten`; `deltaFree_abs_le_two`.
-/

namespace YMEP.StrandEq

open Real YMEP.Lepton YMEP.Crystal

inductive Rep | fermion | boson
  deriving DecidableEq

/-- `δ_sector`: `(φ_geom(rep) − φ_geom(fermion))/(2π)`, with `φ_geom(boson) = −3/4`. -/
noncomputable def sectorOf : Rep → ℝ
  | .fermion => 0
  | .boson => YMEP.AlphaParams.phiBoson 10 / (2 * π)

/-- FREE-knot offset `δ_vertex + δ_Friedel + δ_sector` (the script's formulas use `|N|`). -/
noncomputable def deltaFree (N : ℕ) (rep : Rep) : ℝ :=
  YMEP.PhaseSlip.deltaSlip 10 xiB AF (1.5 * xiB) phiZak (sectorOf rep) |(N : ℝ)|

/-- LOCKED offset for `N ≤ N_c`. -/
noncomputable def deltaPNv (N : ℕ) : ℝ := YMEP.AlphaParams.deltaPN YMEP.AlphaParams.alpha 10 N

/-- offset by class (`breather` → `0`, `N = 1` → electron `δ_e(R*)`, locked `N ≤ 10` → `δ_PN`, otherwise FREE). -/
noncomputable def deltaSlipV (breather : Bool) (N : ℕ) (rep : Rep) : ℝ :=
  if breather then 0
  else if N = 1 then delta Rstar
  else if N ≤ 10 ∧ YMEP.M0.stab N = .locked then deltaPNv N
  else deltaFree N rep

/-- strand equation (breather: `2 N m₀`). -/
noncomputable def massV (m0 : ℝ) (breather : Bool) (N : ℕ) (rep : Rep) : ℝ :=
  if breather then 2 * N * m0 else m0 * |(N : ℝ) + deltaSlipV breather N rep|

theorem mass_breather (m0 : ℝ) (N : ℕ) (rep : Rep) :
    massV m0 true N rep = YMEP.Strand.charmMass m0 N := by
  simp [massV, YMEP.Strand.charmMass]

theorem mass_electron (m0 : ℝ) (rep : Rep) :
    massV m0 false 1 rep = m0 * |1 + delta Rstar| := by
  simp [massV, deltaSlipV]

theorem mass_up_quark (m0 : ℝ) :
    massV m0 false 5 .fermion = m0 * |(5:ℝ) + deltaPNv 5| := by
  have h : YMEP.M0.stab 5 = .locked := YMEP.M0.up_quark_locked
  simp [massV, deltaSlipV, h]

theorem locked_le_ten : ∀ N : ℕ, N ≤ 10 → YMEP.M0.stab N = .locked → N = 5 := by decide

/-- the muon reference: the free offset is zero at `N = 207` for fermions (anchors). -/
theorem delta_muon_zero : deltaSlipV false 207 .fermion = 0 := by
  have h1 : (207 : ℕ) ≠ 1 := by norm_num
  have h2 : ¬ ((207 : ℕ) ≤ 10 ∧ YMEP.M0.stab 207 = .locked) := by
    intro h; omega
  simp only [deltaSlipV, h1, h2, ite_false, deltaFree, sectorOf]
  unfold YMEP.PhaseSlip.deltaSlip
  have : |((207 : ℕ) : ℝ)| = 207 := by norm_num
  rw [this, YMEP.PhaseSlip.deltaVertex_anchor]
  simp [YMEP.PhaseSlip.deltaFriedel_anchor]

theorem sector_abs_le : ∀ rep : Rep, |sectorOf rep| ≤ 0.12 := by
  intro rep
  cases rep
  · simp [sectorOf]; norm_num
  · unfold sectorOf
    rw [YMEP.AlphaParams.phiBoson_ten]
    obtain ⟨a, b⟩ := YMEP.PhaseSlip.delta_sector_boson_bounds
    have e : (-3 / 4 : ℝ) / (2 * π) = (-0.75 : ℝ) / (2 * π) := by norm_num
    rw [e, abs_le]; constructor <;> linarith

theorem deltaFree_abs_le_two (N : ℕ) (hN : 1 ≤ N) (rep : Rep) : |deltaFree N rep| ≤ 2 := by
  obtain ⟨a1, a2⟩ := AF_val
  have hNpos : (0:ℝ) < |(N : ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg N)]; exact_mod_cast hN
  have hx : 0 < xiB := lt_trans (by norm_num) (xi_val.1)
  unfold deltaFree
  exact YMEP.PhaseSlip.abs_deltaSlip_le (by norm_num) hx hNpos (by linarith) (by linarith) (sector_abs_le rep)

/-! ### Peierls–Nabarro profile (retrieved solved form)

Retrieved (web, 2026-10-30; secondary summaries of Nabarro's solution): the Peierls–Nabarro dislocation disregistry is
`φ(x) = b/2 + (b/π) arctan(x/ζ)` with core half-width `ζ` (edge: `ζ = d/[2(1−ν)]`); the energy barrier is the difference between
site-centred and bond-centred kinks. The exponential closed form of the barrier was **not** retrieved (UNVERIFIED, OPEN). -/

/-- normalised Peierls–Nabarro profile `φ(x)/b = 1/2 + (1/π) arctan(x/ζ)`. -/
noncomputable def peierlsProfile (ζ x : ℝ) : ℝ := 1 / 2 + (1 / π) * arctan (x / ζ)

theorem peierlsProfile_neg (ζ x : ℝ) : peierlsProfile ζ (-x) = 1 - peierlsProfile ζ x := by
  unfold peierlsProfile
  rw [neg_div, arctan_neg]; ring

theorem peierlsProfile_mem {ζ : ℝ} (_hζ : 0 < ζ) (x : ℝ) : 0 < peierlsProfile ζ x ∧ peierlsProfile ζ x < 1 := by
  unfold peierlsProfile
  have h1 := arctan_lt_pi_div_two (x / ζ)
  have h2 := neg_pi_div_two_lt_arctan (x / ζ)
  have hp : 0 < π := pi_pos
  constructor
  · have : (1 / π) * arctan (x / ζ) > (1 / π) * (-(π / 2)) := by
      apply mul_lt_mul_of_pos_left h2 (by positivity)
    have e : (1 / π) * (-(π / 2)) = -(1 / 2) := by field_simp
    linarith
  · have : (1 / π) * arctan (x / ζ) < (1 / π) * (π / 2) := by
      apply mul_lt_mul_of_pos_left h1 (by positivity)
    have e : (1 / π) * (π / 2) = 1 / 2 := by field_simp
    linarith

theorem peierlsProfile_strictMono {ζ : ℝ} (hζ : 0 < ζ) : StrictMono (peierlsProfile ζ) := by
  intro a b hab
  unfold peierlsProfile
  have : arctan (a / ζ) < arctan (b / ζ) := arctan_strictMono (by gcongr)
  have hp : 0 < 1 / π := by positivity
  nlinarith

/-- `δ_PN` is the Peierls–Nabarro profile evaluated at `x = N_c` with half-width `ζ = N`:
    `δ_PN = −2 (1 + α(N_c + π)) (φ(N_c)/b − 1/2)`. -/
theorem deltaPN_eq_profile (α n N : ℝ) (_hN : N ≠ 0) :
    YMEP.AlphaParams.deltaPN α n N = -2 * (1 + α * (n + π)) * (peierlsProfile N n - 1 / 2) := by
  unfold YMEP.AlphaParams.deltaPN peierlsProfile
  field_simp
  ring

/-! ### Peierls–Nabarro barrier of the discrete sine-Gordon chain (retrieved, agent-reach / Jina Reader)

Source (CITED): Braun & Kivshar, Phys. Rep. 306 (1998) 1–108, §2.3, Eq. (2.50) (Pokrovsky 1981 Poisson-summation result): for a wide kink (`g ≫ 1`)
`E_PN^{(0)} = 32 π² g / sinh(π²√g) · (1 + 1/(2π² g)) ≈ 64 π² g e^{−π²√g}`.
(Glyph note: the PDF text renders `≫` as `<`; the reading is fixed by the asymptotics `sinh x ≈ eˣ/2`, which reproduces `64π² g e^{−π²√g}`.) -/

/-- bare Peierls–Nabarro barrier, Eq. (2.50). -/
noncomputable def pnBarrier0 (g : ℝ) : ℝ :=
  32 * π ^ 2 * g / sinh (π ^ 2 * √g) * (1 + 1 / (2 * π ^ 2 * g))

theorem pnBarrier0_pos {g : ℝ} (hg : 0 < g) : 0 < pnBarrier0 g := by
  unfold pnBarrier0
  have hs : 0 < sinh (π ^ 2 * √g) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

/-- the exponential asymptotic form is a lower bound: `64π² g e^{−π²√g} (1 + 1/(2π²g)) < E_PN^{(0)}`. -/
theorem pnBarrier0_gt_exp {g : ℝ} (hg : 0 < g) :
    64 * π ^ 2 * g * exp (-(π ^ 2 * √g)) * (1 + 1 / (2 * π ^ 2 * g)) < pnBarrier0 g := by
  unfold pnBarrier0
  set x := π ^ 2 * √g with hx
  have hxpos : 0 < x := by positivity
  have hs : sinh x = (exp x - exp (-x)) / 2 := Real.sinh_eq x
  have hexp : 0 < exp (-x) := exp_pos _
  have hexp1 : exp (-x) < exp x := exp_lt_exp.mpr (by linarith)
  have hspos : 0 < sinh x := Real.sinh_pos_iff.mpr hxpos
  have hlt : sinh x < exp x / 2 := by rw [hs]; linarith
  have hk : 0 < 1 + 1 / (2 * π ^ 2 * g) := by positivity
  have hnum : 0 < 32 * π ^ 2 * g := by positivity
  have key : 2 * exp (-x) < 1 / sinh x := by
    rw [lt_div_iff₀ hspos]
    have : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [this]
  calc 64 * π ^ 2 * g * exp (-x) * (1 + 1 / (2 * π ^ 2 * g))
      = 32 * π ^ 2 * g * (2 * exp (-x)) * (1 + 1 / (2 * π ^ 2 * g)) := by ring
    _ < 32 * π ^ 2 * g * (1 / sinh x) * (1 + 1 / (2 * π ^ 2 * g)) := by gcongr
    _ = 32 * π ^ 2 * g / sinh x * (1 + 1 / (2 * π ^ 2 * g)) := by ring

end YMEP.StrandEq
