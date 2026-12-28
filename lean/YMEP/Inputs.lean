import YMEP.CrystalParamsNumerics
import YMEP.M0Numerics
import YMEP.V2Constants
import YMEP.PDGInputs

/-!
# YMEP.Inputs — the inputs of the derivation and where a measured mass can enter (§1.2, §2; row D11)

Statements proved: `mPlStarOf_default`; `m0Of_default_bounds` (`0.510425 < m₀ < 0.510429`); `AF_val_tight`; `AF_measured_val`;
`AF_closure_vs_measured` (`10⁻⁷ < A_F^{meas} − A_F^{closure} < 6×10⁻⁷`).
-/

namespace YMEP.Inputs

open Real YMEP.V2Constants

/-- the inputs of the derivation (no particle mass). -/
structure InputRec where
  alpha : ℝ
  G : ℝ
  hPlanck : ℝ
  cLight : ℝ
  eCharge : ℝ

noncomputable def inputsDefault : InputRec :=
  { alpha := YMEP.AlphaParams.alpha, G := Gnewton, hPlanck := YMEP.V2Constants.hPlanck,
    cLight := YMEP.V2Constants.cLight, eCharge := YMEP.V2Constants.eCharge }

/-- `M*_Pl` in MeV from the inputs. -/
noncomputable def mPlStarOf (I : InputRec) : ℝ :=
  sqrt ((I.hPlanck / (2 * π)) * I.cLight / I.G) / ((I.eCharge / I.cLight ^ 2) * 1e6) / sqrt (8 * π)

theorem mPlStarOf_default : mPlStarOf inputsDefault = mPlStarMeV := rfl

/-- `m₀` from the inputs and the topological integers `(1, 1000, 15, 11)`. -/
noncomputable def m0Of (I : InputRec) : ℝ :=
  YMEP.M0.m0Formula 1 1000 15 (mPlStarOf I) I.alpha 11 (cos (π / 10) ^ 2)

theorem m0Of_default_bounds : 0.510425 < m0Of inputsDefault ∧ m0Of inputsDefault < 0.510429 :=
  YMEP.M0Num.m0_bounds_constants

/-! ### `A_F`: closure versus measured ratio -/

theorem AF_val_tight : 0.5861130 < YMEP.Crystal.AF ∧ YMEP.Crystal.AF < 0.5861132 := by
  obtain ⟨x1, x2⟩ := YMEP.Crystal.xi_val
  obtain ⟨r1, r2⟩ := YMEP.Lepton.Rstar_bounds
  obtain ⟨s1, s2⟩ := YMEP.Crystal.sqrt34_bounds
  have hx : 0 < YMEP.Lepton.xiB := lt_trans (by norm_num) x1
  have hr : 0 < YMEP.Lepton.Rstar := lt_trans (by norm_num) r1
  unfold YMEP.Crystal.AF
  constructor
  · have h1 : (0.5861130 : ℝ) < (1 / 0.00714603371) * (1 / 206.76839) * 0.866025403 := by norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : (1 / 0.00714603364 : ℝ) * (1 / 206.76838) * 0.866025404 < 0.5861132 := by norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

/-- `A_F` with the measured ratio `m_e/m_μ` (PDG 2024 values of the scripts). -/
noncomputable def AFmeas : ℝ :=
  (1 / YMEP.Lepton.xiB) * (((YMEP.PDG.td_e : ℚ) : ℝ) / ((YMEP.PDG.td_mu : ℚ) : ℝ)) * √(3 / 4)

theorem AF_measured_val : 0.5861133 < AFmeas ∧ AFmeas < 0.5861135 := by
  obtain ⟨x1, x2⟩ := YMEP.Crystal.xi_val
  obtain ⟨s1, s2⟩ := YMEP.Crystal.sqrt34_bounds
  have hx : 0 < YMEP.Lepton.xiB := lt_trans (by norm_num) x1
  have he : (((YMEP.PDG.td_e : ℚ) : ℝ) / ((YMEP.PDG.td_mu : ℚ) : ℝ)) = (51099895 / 100000000) / (1056583755 / 10000000) := by
    norm_num [YMEP.PDG.td_e, YMEP.PDG.td_mu]
  unfold AFmeas
  rw [he]
  constructor
  · have h1 : (0.5861133 : ℝ) < (1 / 0.00714603371) * ((51099895 / 100000000) / (1056583755 / 10000000)) * 0.866025403 := by
      norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : (1 / 0.00714603364 : ℝ) * ((51099895 / 100000000) / (1056583755 / 10000000)) * 0.866025404 < 0.5861135 := by
      norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

theorem AF_closure_vs_measured : 1e-7 < AFmeas - YMEP.Crystal.AF ∧ AFmeas - YMEP.Crystal.AF < 6e-7 := by
  obtain ⟨a1, a2⟩ := AF_val_tight
  obtain ⟨m1, m2⟩ := AF_measured_val
  constructor <;> linarith

/-! ### Product enclosures and the PDG muon mass (re-search results) -/

/-- endpoint rule for a product of two positive enclosures (retrieved: interval arithmetic, extreme values at the endpoints). -/
theorem product_enclosure {a a' b b' x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx1 : a ≤ x) (hx2 : x ≤ a') (hy1 : b ≤ y) (hy2 : y ≤ b') : a * b ≤ x * y ∧ x * y ≤ a' * b' := by
  constructor
  · exact mul_le_mul hx1 hy1 hb.le (by linarith)
  · exact mul_le_mul hx2 hy2 (by linarith) (by linarith)

/-- relative widths multiply: `a' ≤ (1+ε)a`, `b' ≤ (1+δ)b` ⇒ `a'b' ≤ (1+ε)(1+δ)ab`. -/
theorem product_rel_width {a a' b b' ε δ : ℝ} (ha : 0 < a) (_hb : 0 < b) (hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (h1 : a' ≤ (1 + ε) * a) (h2 : b' ≤ (1 + δ) * b) (hb' : 0 ≤ b') :
    a' * b' ≤ (1 + ε) * (1 + δ) * (a * b) := by
  calc a' * b' ≤ ((1 + ε) * a) * b' := by gcongr
    _ ≤ ((1 + ε) * a) * ((1 + δ) * b) := by gcongr
    _ = (1 + ε) * (1 + δ) * (a * b) := by ring

/-- PDG live listing: `m_μ = 105.6583755 ± 0.0000023` MeV; this is the value in `PDGInputs.td_mu`. -/
theorem td_mu_is_pdg : YMEP.PDG.td_mu = 105.6583755 := by
  norm_num [YMEP.PDG.td_mu]

end YMEP.Inputs
