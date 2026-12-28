import YMEP.GhostSpectrum
import YMEP.CrystalDerivations
import Mathlib.Analysis.Complex.Exponential

/-!
# Conditional framed configurations of unoccupied strand sectors

Sources: arXiv:1611.05460, eqs. (9),(16), and hep-th/9110069:
SU(2)_k relative twist exp(2 pi i j(j+1)/(k+2)). A cyclic boundary
phase shifts a longitudinal label by phase/(2 pi).

Physical hypothesis: a framed internal-channel eigenphase enters the same
boundary quantization as the strand's existing sector phase. This module
proves consequences of that explicit extension, not its physical realization.
The internal SU(2) label is not the four-dimensional particle spin.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace YMEP.GhostCfg
open Real YMEP.BA YMEP.BR

/-- Twice the internal spin j, with the integrable label range at level 10. -/
abbrev Channel := Fin 11

/-- Fractional conformal weight: a fixed representative of the relative phase. -/
def twistWeight (r : Channel) : ℚ := ((r.val * (r.val + 2)) % 48 : ℕ) / 48

/-- Unreduced level-10 conformal weight. -/
def rawWeight (r : Channel) : ℚ := (r.val * (r.val + 2) : ℕ) / 48

theorem weight_table : (List.finRange 11).map twistWeight =
    [0, 1/16, 1/6, 5/16, 1/2, 35/48, 0, 5/16, 2/3, 1/16, 1/2] := by
  decide +kernel

theorem weight_range (r : Channel) : 0 ≤ twistWeight r ∧ twistWeight r < 1 := by
  fin_cases r <;> norm_num [twistWeight]

theorem raw_weight_wzw (r : Channel) :
    (rawWeight r : ℝ) = YMEP.CrystalDer.hWZW ((r.val : ℝ) / 2) 10 := by
  unfold rawWeight YMEP.CrystalDer.hWZW
  push_cast
  ring

/-- Reduction modulo one preserves the unreduced weight up to an integer. -/
theorem raw_weight_lift (r : Channel) :
    rawWeight r = twistWeight r + ((r.val * (r.val + 2)) / 48 : ℕ) := by
  fin_cases r <;> norm_num [rawWeight, twistWeight]

/-- The unoccupied N=33 label is in the existing certified list. -/
theorem thirty_three_unoccupied : 33 ∈ YMEP.Tpcm.ghostList := by decide +kernel

/-- A whole turn changes the phase lift but not the complex holonomy. -/
theorem whole_turn_holonomy (x : ℂ) :
    Complex.exp (x + 2 * (π : ℂ) * Complex.I) = Complex.exp x := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The boundary-phase transfer cancels the angular unit exactly. -/
theorem boundary_shift (phi w : ℝ) :
    (phi + 2 * π * w) / (2 * π) = phi / (2 * π) + w := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp

/-- Conditional boundary equation, before assigning the dimensional mass scale. -/
theorem boundary_quantization (n d w : ℝ) :
    2 * π * (n + d + w) = 2 * π * n + 2 * π * d + 2 * π * w := by ring

/-- Exact holonomy equation for the translated boundary eigenvalue. -/
theorem configured_holonomy (n d w : ℝ) :
    Complex.exp (((2 * π * ((n+d+w)-n-d) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((2 * π * w : ℝ) : ℂ) * Complex.I) := by
  have h : 2 * π * ((n+d+w)-n-d) = 2 * π * w := by ring
  rw [h]

/-- f is the integer framing change; f=-1,0,+1 is the minimal family below. -/
noncomputable def massCfg (N : ℕ) (r : Channel) (f : ℤ) : ℝ :=
  m0S * |(N : ℝ) + YMEP.StrandEq.deltaSlipV false N .boson +
    (f : ℝ) * (twistWeight r : ℝ)|

theorem zero_framing (N : ℕ) (r : Channel) :
    massCfg N r 0 = YMEP.StrandEq.massV m0S false N .boson := by
  simp [massCfg, YMEP.StrandEq.massV]

/-- Central-input numerical enclosure for the N=33 unframed boson branch. -/
def delta33B : Ball := deltaFreeB xiBall phiBall AFBall secBosonB 33

theorem delta33_mem : Mem (YMEP.StrandEq.deltaSlipV false 33 .boson) delta33B := by
  rw [dsv_free 33 .boson (by norm_num) (by omega)]
  exact mem_deltaFree mem_secBoson 33

/-- Ball for every finite configuration; no experimental value enters it. -/
def config33B (r : Channel) (f : ℤ) : Ball :=
  mul m0B (add (add (const 33) delta33B) (const ((f : ℚ) * twistWeight r)))

theorem config33_mem (r : Channel) (f : ℤ)
    (hp : 0 < (add (add (const 33) delta33B) (const ((f : ℚ) * twistWeight r))).c -
      (add (add (const 33) delta33B) (const ((f : ℚ) * twistWeight r))).r) :
    Mem (massCfg 33 r f) (config33B r f) := by
  have hs := mem_add (mem_add (mem_const 33) delta33_mem)
    (mem_const ((f : ℚ) * twistWeight r))
  have hs' : Mem ((33 : ℝ) + YMEP.StrandEq.deltaSlipV false 33 .boson +
      (f : ℝ) * (twistWeight r : ℝ))
      (add (add (const 33) delta33B) (const ((f : ℚ) * twistWeight r))) := by
    convert hs using 1; push_cast; ring
  exact mem_mul mem_m0S (mem_abs_pos hs' hp)

theorem baseline33_mass : |massCfg 33 0 0 - 17.027832| ≤ 0.000001 :=
  bound_of_mem (config33_mem 0 0 (by decide +kernel)) (by decide +kernel)

theorem framed33_mass : |massCfg 33 3 (-1) - 16.868324| ≤ 0.000002 :=
  bound_of_mem (config33_mem 3 (-1) (by decide +kernel)) (by decide +kernel)

/-- The cited combined estimate supplies an interval, not an input to the spectrum. -/
theorem framed33_combined_one_sigma : |massCfg 33 3 (-1) - 16.88| < 0.05 := by
  have h := framed33_mass
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- Independent statistical and systematic standard errors added in quadrature. -/
theorem framed33_carbon_one_sigma :
    (massCfg 33 3 (-1) - 17.03) ^ 2 < (0.11 : ℝ) ^ 2 + (0.20 : ℝ) ^ 2 := by
  have h := framed33_mass
  rw [abs_le] at h
  nlinarith [h.1, h.2]

/-- The baseline discrepancy must remain visible. -/
theorem baseline_outside_combined_one_sigma : 0.05 < |massCfg 33 0 0 - 16.88| := by
  have h := baseline33_mass
  rw [abs_le] at h
  rw [abs_of_pos (by linarith [h.1] : 0 < massCfg 33 0 0 - 16.88)]
  linarith [h.1]

/-- The successful internal labels share a fractional twist, not a selected real offset. -/
theorem matching_weights : twistWeight 3 = 5/16 ∧ twistWeight 7 = 5/16 := by
  norm_num [twistWeight]

/-- Numerical enclosure of the input-derived mass unit, independent of observations. -/
theorem mass_unit_enclosure : |m0S - 0.510426609| ≤ 0.00000001 :=
  bound_of_mem mem_m0S (by decide +kernel)

/-- All minimal framing orientations stay on the positive longitudinal branch. -/
theorem config33_linear (r : Channel) (f : ℤ) (hf : -1 ≤ f ∧ f ≤ 1) :
    massCfg 33 r f = massCfg 33 0 0 + m0S * (f : ℝ) * (twistWeight r : ℝ) := by
  have hd := YMEP.StrandEq.deltaFree_abs_le_two 33 (by norm_num) .boson
  have he := dsv_free 33 .boson (by norm_num) (by omega)
  rw [← he] at hd
  rw [abs_le] at hd
  have hw := weight_range r
  have hw0 : (0 : ℝ) ≤ (twistWeight r : ℝ) := by exact_mod_cast hw.1
  have hw1 : (twistWeight r : ℝ) ≤ 1 := by exact_mod_cast le_of_lt hw.2
  have hf0 : (-1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf.1
  have hf1 : (f : ℝ) ≤ 1 := by exact_mod_cast hf.2
  have hprod : -1 ≤ (f : ℝ) * (twistWeight r : ℝ) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (f : ℝ) + 1) hw0]
  have hpos : 0 ≤ (33 : ℝ) + YMEP.StrandEq.deltaSlipV false 33 .boson +
      (f : ℝ) * (twistWeight r : ℝ) := by linarith [hd.1]
  have hb : 0 ≤ (33 : ℝ) + YMEP.StrandEq.deltaSlipV false 33 .boson := by linarith [hd.1]
  unfold massCfg
  simp only [Int.cast_zero, zero_mul, add_zero]
  norm_num only [Nat.cast_ofNat]
  rw [abs_of_nonneg hpos, abs_of_nonneg hb]
  ring

/-- Exhaustive negative-twist interval classification for all 11 internal labels. -/
theorem negative_one_sigma_iff (r : Channel) :
    |massCfg 33 r (-1) - 16.88| < 0.05 ↔ r.val = 3 ∨ r.val = 7 := by
  have hl := config33_linear r (-1) (by norm_num)
  have hb := baseline33_mass
  have hu := mass_unit_enclosure
  rw [abs_le] at hb hu
  fin_cases r <;> norm_num [twistWeight] at hl ⊢
  all_goals first
    | (apply abs_lt.mpr; constructor <;> nlinarith [hb.1,hb.2,hu.1,hu.2])
    | (apply le_trans ?_ (le_abs_self _); nlinarith [hb.1,hb.2,hu.1,hu.2])
    | (apply le_trans ?_ (neg_le_abs _); nlinarith [hb.1,hb.2,hu.1,hu.2])

/-- Nonnegative minimal twists do not meet the tighter combined mass interval. -/
theorem nonnegative_outside (r : Channel) (f : ℤ) (hf : 0 ≤ f ∧ f ≤ 1) :
    0.05 < |massCfg 33 r f - 16.88| := by
  have hl := config33_linear r f (by omega)
  have hb := baseline33_mass
  have hu := mass_unit_enclosure
  rw [abs_le] at hb hu
  have hw : (0 : ℝ) ≤ (twistWeight r : ℝ) := by exact_mod_cast (weight_range r).1
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf.1
  have hmul : 0 ≤ m0S * (f : ℝ) * (twistWeight r : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith [hu.1]) hf0) hw
  have hp : 0 < massCfg 33 r f - 16.88 := by linarith [hb.1]
  rw [abs_of_pos hp]
  linarith [hb.1]

/-- Complete minimal-family classification, including both orientations and baseline. -/
theorem minimal_family_one_sigma_iff (r : Channel) (f : ℤ) (hf : -1 ≤ f ∧ f ≤ 1) :
    |massCfg 33 r f - 16.88| < 0.05 ↔ f = -1 ∧ (r.val = 3 ∨ r.val = 7) := by
  by_cases hneg : f = -1
  · subst f
    simp only [true_and, negative_one_sigma_iff]
  · have hnon : 0 ≤ f := by omega
    have h := nonnegative_outside r f ⟨hnon,hf.2⟩
    constructor
    · intro hh; linarith
    · rintro ⟨hh,_⟩; exact (hneg hh).elim

/-- The r=4 half-turn pair has the same mass gap at every positive branch. -/
theorem half_turn_gap (N : ℕ)
    (hp : (1/2 : ℝ) ≤ (N : ℝ) + YMEP.StrandEq.deltaSlipV false N .boson) :
    massCfg N 4 0 - massCfg N 4 (-1) = m0S / 2 := by
  have hw : (twistWeight 4 : ℝ) = 1/2 := by norm_num [twistWeight]
  unfold massCfg
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, add_zero, hw, neg_mul, one_mul]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- Reduced-mass transfer from exothermic two-body kinematics, arXiv:2609.04673 eq.(2). -/
noncomputable def recoilPeak (m M gap : ℝ) : ℝ := m / (m + M) * gap

theorem reduced_mass_recoil {m M gap : ℝ} (hM : M ≠ 0) :
    ((m * M / (m + M)) * gap) / M = recoilPeak m M gap := by
  unfold recoilPeak
  field_simp

/-- Dimensionless kinematics: only the mass ratio enters the recoil fraction. -/
theorem recoil_ratio {m M gap : ℝ} (hM : M ≠ 0) :
    recoilPeak m M gap = ((m / M) / (1 + m / M)) * gap := by
  unfold recoilPeak
  field_simp; ring

/-- A whole heavy-state family, rather than an index fitted to a single event. -/
theorem heavy_recoil_bounds {m M : ℝ} (hM : 0 < M) (hm : 6 * M ≤ m) :
    3 * m0S / 7 ≤ recoilPeak m M (m0S / 2) ∧
    recoilPeak m M (m0S / 2) ≤ m0S / 2 := by
  have hunit := mass_unit_enclosure
  rw [abs_le] at hunit
  have hu : 0 < m0S := by linarith [hunit.1]
  have hd : 0 < m + M := by linarith
  have hlo : (6/7 : ℝ) ≤ m / (m + M) := by
    rw [le_div_iff₀ hd]
    linarith
  have hhi : m / (m + M) ≤ 1 := by
    rw [div_le_one hd]
    linarith
  unfold recoilPeak
  constructor <;> nlinarith

/-- The entire specified heavy-state peak interval is inside the measured 1-sigma interval.
Independent 23 keV statistical and systematic errors are added in quadrature. -/
theorem heavy_recoil_one_sigma {m M : ℝ} (hM : 0 < M) (hm : 6 * M ≤ m) :
    (recoilPeak m M (m0S / 2) - 0.248) ^ 2 < (0.023 : ℝ) ^ 2 + (0.023 : ℝ) ^ 2 := by
  obtain ⟨hl, hh⟩ := heavy_recoil_bounds hM hm
  have hu := mass_unit_enclosure
  rw [abs_le] at hu
  have hlo : 0.218 < recoilPeak m M (m0S / 2) := by linarith [hu.1]
  have hhi : recoilPeak m M (m0S / 2) < 0.256 := by linarith [hu.2]
  nlinarith

/-- The heavy-family cut `6 * M ≤ m` is the smallest integer ratio placing the whole window inside
the quadrature 1-sigma band: at `m = 5 * M` the peak `5 m₀/12` lies below the band. -/
theorem ratio_five_outside_one_sigma {M : ℝ} (hM : 0 < M) :
    (0.023 : ℝ) ^ 2 + (0.023 : ℝ) ^ 2 < (recoilPeak (5 * M) M (m0S / 2) - 0.248) ^ 2 := by
  have hu := mass_unit_enclosure
  rw [abs_le] at hu
  have hr : recoilPeak (5 * M) M (m0S / 2) = 5 * m0S / 12 := by
    unfold recoilPeak
    have hd : (5 * M + M) ≠ 0 := by linarith
    field_simp
    ring
  rw [hr]
  have hhi : 5 * m0S / 12 < 0.2127 := by linarith [hu.2]
  nlinarith

/-- Exact zero-incoming-speed recoil from two-body energy-momentum conservation.
PDG Kinematics, two-body energy formula, with final masses M and m-gap. -/
noncomputable def exactRecoil (m M gap : ℝ) : ℝ :=
  gap * (2 * m - gap) / (2 * (m + M))

/-- Here ER is the nuclear kinetic energy. Conservation fixes it uniquely. -/
theorem recoil_from_conservation {m M gap ER : ℝ} (hd : m + M ≠ 0)
    (h : (m - ER)^2 - (ER^2 + 2 * M * ER) = (m - gap)^2) :
    ER = exactRecoil m M gap := by
  unfold exactRecoil
  apply (eq_div_iff (mul_ne_zero (by norm_num) hd)).2
  nlinarith [h]

/-- Exact error of the reduced-mass approximation, with no asymptotic remainder. -/
theorem recoil_approximation_error {m M gap : ℝ} (hd : m + M ≠ 0) :
    recoilPeak m M gap - exactRecoil m M gap = gap^2 / (2 * (m + M)) := by
  unfold recoilPeak exactRecoil
  field_simp; ring

/-- For a target above 10 GeV and the mass-ratio family, the correction is below 1 eV. -/
theorem recoil_error_sub_eV {m M : ℝ} (hM : 10000 ≤ M) (hm : 6 * M ≤ m) :
    0 ≤ recoilPeak m M (m0S / 2) - exactRecoil m M (m0S / 2) ∧
    recoilPeak m M (m0S / 2) - exactRecoil m M (m0S / 2) < 0.000001 := by
  have hd : 0 < m + M := by linarith
  rw [recoil_approximation_error (ne_of_gt hd)]
  have hu := mass_unit_enclosure
  rw [abs_le] at hu
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * (m + M))).2
    nlinarith [hu.1, hu.2]

/-- The exact recoil, as well as its approximation, is inside the quoted interval. -/
theorem exact_recoil_one_sigma {m M : ℝ} (hM : 10000 ≤ M) (hm : 6 * M ≤ m) :
    (exactRecoil m M (m0S / 2) - 0.248)^2 < (0.023 : ℝ)^2 + (0.023 : ℝ)^2 := by
  obtain ⟨hl,hh⟩ := heavy_recoil_bounds (by linarith : 0 < M) hm
  obtain ⟨he0,he1⟩ := recoil_error_sub_eV hM hm
  have hu := mass_unit_enclosure
  rw [abs_le] at hu
  have hlo : 0.218 < exactRecoil m M (m0S / 2) := by linarith [hu.1]
  have hhi : exactRecoil m M (m0S / 2) < 0.256 := by linarith [hu.2]
  nlinarith

/-- A possible virtual exchange has a pole condition, not a new asymptotic particle label. -/
def poleDenominator (s mass : ℝ) : ℝ := s - mass ^ 2

theorem pole_location (s mass : ℝ) : poleDenominator s mass = 0 ↔ s = mass ^ 2 := by
  unfold poleDenominator
  exact sub_eq_zero

theorem spacelike_no_pole {s mass : ℝ} (hs : s ≤ 0) (hm : 0 < mass) :
    poleDenominator s mass < 0 := by
  unfold poleDenominator
  nlinarith [sq_pos_of_pos hm]

end YMEP.GhostCfg

