import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# YMEP.PDGInputs — the measured inputs hard-coded in the phase-1 v1 scripts

Three scripts in phase 1 each carry their own copy of "PDG 2024" masses:

* `generator2/3/4.py`                — GeV, nine charged fermions (`M_U … M_TAU`);
* `particle_topological_defect_analysis{,_v2,_v2a}.py` — MeV, fermions + W, Z, H;
* `particle_phys.py`                 — MeV, same list, different values for μ, τ, t, H.

All values are stored as exact rationals so that cross-script equalities can be stated as theorems.
This file is the single source of numbers for the other phase-1 files.
-/

namespace YMEP.PDG

/-! ### generator2/3/4.py (GeV) -/
def gen_u : ℚ := 216/100000
def gen_d : ℚ := 470/100000
def gen_s : ℚ := 935/10000
def gen_c : ℚ := 1273/1000
def gen_b : ℚ := 4183/1000
def gen_t : ℚ := 1724/10
def gen_e : ℚ := 51099895/100000000000
def gen_mu : ℚ := 1056583755/10000000000
def gen_tau : ℚ := 177693/100000
/-- Higgs vev in GeV (`HIGGS_VEV`). -/
def gen_vev : ℚ := 24622/100

/-! ### particle_topological_defect_analysis*.py (MeV) -/
def td_e : ℚ := 51099895/100000000
def td_mu : ℚ := 1056583755/10000000
def td_tau : ℚ := 177693/100
def td_u : ℚ := 216/100
def td_d : ℚ := 470/100
def td_s : ℚ := 935/10
def td_c : ℚ := 1273
def td_b : ℚ := 4183
def td_t : ℚ := 172400
def td_W : ℚ := 803692/10
def td_Z : ℚ := 91188
def td_H : ℚ := 125200

/-! ### particle_phys.py (MeV) -/
def pp_e : ℚ := 51099895/100000000
def pp_mu : ℚ := 1056583745/10000000
def pp_tau : ℚ := 177686/100
def pp_u : ℚ := 216/100
def pp_d : ℚ := 470/100
def pp_s : ℚ := 935/10
def pp_c : ℚ := 1273
def pp_b : ℚ := 4183
def pp_t : ℚ := 172570
def pp_W : ℚ := 803692/10
def pp_Z : ℚ := 91188
def pp_H : ℚ := 125110

/-- generator*.py (GeV) and the defect-analysis scripts (MeV) agree on all nine fermions. -/
theorem generator_matches_defect :
    1000 * gen_u = td_u ∧ 1000 * gen_d = td_d ∧ 1000 * gen_s = td_s ∧
    1000 * gen_c = td_c ∧ 1000 * gen_b = td_b ∧ 1000 * gen_t = td_t ∧
    1000 * gen_e = td_e ∧ 1000 * gen_mu = td_mu ∧ 1000 * gen_tau = td_tau := by
  norm_num [gen_u, gen_d, gen_s, gen_c, gen_b, gen_t, gen_e, gen_mu, gen_tau,
    td_u, td_d, td_s, td_c, td_b, td_t, td_e, td_mu, td_tau]

/-- `particle_phys.py` uses different values from the other scripts for μ, τ, t, H. -/
theorem particle_phys_differs :
    pp_mu ≠ td_mu ∧ pp_tau ≠ td_tau ∧ pp_t ≠ td_t ∧ pp_H ≠ td_H := by
  norm_num [pp_mu, td_mu, pp_tau, td_tau, pp_t, td_t, pp_H, td_H]

/-- ... and agrees on the other eight. -/
theorem particle_phys_agrees :
    pp_e = td_e ∧ pp_u = td_u ∧ pp_d = td_d ∧ pp_s = td_s ∧
    pp_c = td_c ∧ pp_b = td_b ∧ pp_W = td_W ∧ pp_Z = td_Z := by
  norm_num [pp_e, td_e, pp_u, td_u, pp_d, td_d, pp_s, td_s, pp_c, td_c, pp_b, td_b,
    pp_W, td_W, pp_Z, td_Z]

end YMEP.PDG
