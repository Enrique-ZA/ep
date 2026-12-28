import Mathlib.Tactic.NormNum
import YMEP.PDGInputs

/-!
# YMEP.ContextData — arithmetic facts from the non-script context files

Sources: `mass_predictions_v17_Hopf_closure.txt`, `run_output.txt`, `residuals.dat`, `spectrum.dat`.

Statements proved: `hopf_integers` (`3+1+7 = 11`, `4·5/2 = 10`, `5·6/2 = 15`, `10³ = 1000`);
`residuals_chi2` (`Σ z² ∈ (0.017473, 0.017475)` over the 12 rows of `residuals.dat`); `residuals_small`
(`|z| < 0.1`); `txt_vs_c_port_chi2` (`0.206724 ≠ 0.017474`); `m0_txt_vs_script`; `charm_even`
(`1247 + 1247` is even); `spectrum_counts`.
-/

namespace YMEP.ContextData

/-- v17 postulate-1 integer arithmetic. -/
theorem hopf_integers :
    (3 + 1 + 7 = 11) ∧ (4 * 5 / 2 = 10) ∧ (5 * 6 / 2 = 15) ∧ (10 ^ 3 = 1000) := by decide

/-- The 12 `z` values of `residuals.dat`. -/
def zs : List ℚ :=
  [-0.098276, -0.030478, 0.045499, -0.020540, -0.055960, 0.000861,
   0.011309, 0.020775, -0.025999, 0.003596, 0.003393, 0.001698]

theorem residuals_chi2 :
    (0.017473 : ℚ) < (zs.map fun z => z ^ 2).sum ∧ (zs.map fun z => z ^ 2).sum < 0.017475 := by
  norm_num [zs]

/-- All twelve residuals are inside 1σ by a large margin (`max |z| < 0.1`). -/
theorem residuals_small : ∀ z ∈ zs, |z| < 0.1 := by
  intro z hz
  simp only [zs, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [abs_of_nonneg, abs_of_nonpos]

/-- χ² quoted in `mass_predictions_v17_Hopf_closure.txt` (0.206724) versus `run_output.txt` (0.017474). -/
theorem txt_vs_c_port_chi2 : (0.206724 : ℚ) ≠ 0.017474 := by norm_num

/-- The two v17 artefacts also disagree on `m₀`'s last digits: `0.5104266090` (txt) vs
    `m_μ/207` with `particle_phys`' muon (`0.51042693…`) — `PDGInputs` / `OddSpectrum.m0`. -/
theorem m0_txt_vs_script : (0.5104266090 : ℚ) ≠ YMEP.PDG.pp_mu / 207 := by
  norm_num [YMEP.PDG.pp_mu]

/-- v17 charm: `N = 1247 + 1247`. -/
theorem charm_even : (1247 + 1247 : ℕ) % 2 = 0 := by decide

/-- Counts stated in `spectrum.dat` (125 000 odd `N ≤ 249999`): 100 000 `free` + 25 000 `locked`;
    exactly 11 are tagged `is_sm` (top, `N = 338091`, lies beyond the table). -/
theorem spectrum_counts : 100000 + 25000 = 125000 ∧ 125000 - 11 = 124989 := by decide

end YMEP.ContextData
