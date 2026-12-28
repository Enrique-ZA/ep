import YMEP.GhostConfigurations
import YMEP.HandTypedDeltas
import YMEP.Identification

/-!
# YMEP.Audit4Checks — certificates for values added in Audit 4

Ball-arithmetic enclosures for numbers that Audit 4 added to the manuscript:
* §9.7: the lines `N_H = 245285` (boson) and `N_t = 338071` (fermion), which the
  nearest-line rule selects for the 2025 central values, and their 2025 pulls. The
  nearest-line optimality over all scanned rivals is `id_Higgs2025` / `id_top2025`, the same
  `IsBest` statement as the Table 3 identifications of `YMEP.Ident`.
* §10.3: the fermion-branch `N = 33` baseline and its two `f = −1` configurations
  inside the combined 1σ interval, and their pulls to three decimals.
* §6.6: the opposite-endpoint offsets (strange at `ξ = α`; bottom and W at `ξ = α(1 − πα)`).
-/

namespace YMEP.Audit4

open YMEP.BA YMEP.BR YMEP.HandTyped

theorem H2025_mem : Mem (YMEP.StrandEq.deltaSlipV false 245285 .boson) (deltaFreeB xiBall phiBall AFBall secBosonB 245285) := by
  rw [dsv_free 245285 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245285

theorem H2025_mass : |YMEP.StrandEq.massV m0S false 245285 .boson - ((1251997523 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std H2025_mem (by decide +kernel)) (by decide +kernel)

theorem H2025_z : |(YMEP.StrandEq.massV m0S false 245285 .boson - ((125200 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((110 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((245285 : ℚ) : ℝ)) - ((-2 / 1000 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 3 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std H2025_mem (by decide +kernel)) (mem_sigStd (110 : ℚ) 245285) (by decide +kernel) (125200 : ℚ))
    (by decide +kernel)

theorem t2025_mem : Mem (YMEP.StrandEq.deltaSlipV false 338071 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 338071) := by
  rw [dsv_free 338071 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338071

theorem t2025_mass : |YMEP.StrandEq.massV m0S false 338071 .fermion - ((1725602312 / 10000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 5 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std t2025_mem (by decide +kernel)) (by decide +kernel)

theorem t2025_z : |(YMEP.StrandEq.massV m0S false 338071 .fermion - ((172560 : ℚ) : ℝ)) / (YMEP.Strand.sigmaEff ((310 : ℚ) : ℝ) ((relQ : ℝ) * m0S) ((338071 : ℚ) : ℝ)) - ((1 / 1000 : ℚ) : ℝ)| ≤ ((1 / 10 ^ 3 : ℚ) : ℝ) :=
  bound_of_mem (mem_zStd (mem_mass_std t2025_mem (by decide +kernel)) (mem_sigStd (310 : ℚ) 338071) (by decide +kernel) (172560 : ℚ))
    (by decide +kernel)

theorem f33_mem : Mem (YMEP.StrandEq.deltaSlipV false 33 .fermion) (deltaFreeB xiBall phiBall AFBall (const 0) 33) := by
  rw [dsv_free 33 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 33

/-- fermion-branch baseline `m_F(33) = 17.088760` MeV. -/
theorem f33_mass : |YMEP.StrandEq.massV m0S false 33 .fermion - ((17088760 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 6 : ℚ) : ℝ) :=
  bound_of_mem (mem_mass_std f33_mem (by decide +kernel)) (by decide +kernel)

/-- fermion branch, `r ∈ {4, 10}`, `f = −1` (`w = 1/2`): inside the combined 1σ interval `16.88 ± 0.05`. -/
theorem f33_half_one_sigma : |YMEP.StrandEq.massV m0S false 33 .fermion - m0S / 2 - 16.88| < 0.05 := by
  have hm := f33_mass; have hu := YMEP.GhostCfg.mass_unit_enclosure
  rw [abs_le] at hm hu; push_cast at hm; rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]

/-- fermion branch, `r ∈ {3, 7}`, `f = −1` (`w = 5/16`): inside the combined 1σ interval. -/
theorem f33_fivesixteenths_one_sigma : |YMEP.StrandEq.massV m0S false 33 .fermion - 5 * m0S / 16 - 16.88| < 0.05 := by
  have hm := f33_mass; have hu := YMEP.GhostCfg.mass_unit_enclosure
  rw [abs_le] at hm hu; push_cast at hm; rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]

/-- strange at the opposite endpoint `ξ = α`: `+0.148835`. -/
theorem strange_c_zero {R : ℝ} (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE YMEP.AlphaParams.alpha R)) :
    |deltaAt YMEP.AlphaParams.alpha R 0 183 - ((148835 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem (mem_deltaAt mem_xiAlpha mem_zero 183 h200 h210 hfix
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- bottom at the opposite endpoint `ξ = α(1 − πα)`: `+0.298329`. -/
theorem bottom_c_pi {R : ℝ} (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) R)) :
    |deltaAt (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) R 0 8195 - ((298329 / 1000000 : ℚ) : ℝ)| ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem (mem_deltaAt mem_xiPi mem_zero 8195 h200 h210 hfix
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- W at the opposite endpoint `ξ = α(1 − πα)`, boson sector: `+0.352576`. -/
theorem W_c_pi {R : ℝ} (h200 : 200 ≤ R) (h210 : R ≤ 210)
    (hfix : R = 207 / (1 + deltaE (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) R)) :
    |deltaAt (YMEP.AlphaParams.xi YMEP.AlphaParams.alpha) R (YMEP.StrandEq.sectorOf .boson) 157455 - ((352576 / 1000000 : ℚ) : ℝ)|
      ≤ ((5 / 10 ^ 7 : ℚ) : ℝ) :=
  bound_of_mem (mem_deltaAt mem_xiPi mem_secBoson 157455 h200 h210 hfix
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)


theorem own_H2025 : Mem (YMEP.Ident.mPred .boson 245285) (massStdB 245285 (deltaFreeB xiBall phiBall AFBall secBosonB 245285)) :=
  mem_mass_std H2025_mem (by decide +kernel)
theorem nb_H2025_245287 : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| < |YMEP.Ident.mPred .boson 245287 - ((125200 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 245287 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245287) (by decide +kernel)) own_H2025 _ (by decide +kernel)
theorem nb_H2025_245283 : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| < |YMEP.Ident.mPred .boson 245283 - ((125200 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 245283 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245283) (by decide +kernel)) own_H2025 _ (by decide +kernel)
theorem nb_H2025_245289 : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| < |YMEP.Ident.mPred .boson 245289 - ((125200 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 245289 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245289) (by decide +kernel)) own_H2025 _ (by decide +kernel)
theorem nb_H2025_245281 : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| < |YMEP.Ident.mPred .boson 245281 - ((125200 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 245281 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245281) (by decide +kernel)) own_H2025 _ (by decide +kernel)
theorem nb_H2025_245291 : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| < |YMEP.Ident.mPred .boson 245291 - ((125200 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 245291 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245291) (by decide +kernel)) own_H2025 _ (by decide +kernel)
theorem nb_H2025_245279 : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| < |YMEP.Ident.mPred .boson 245279 - ((125200 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 245279 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245279) (by decide +kernel)) own_H2025 _ (by decide +kernel)

/-- 2025 central value: `245285` is the nearest line in the same search family as the Table 3 identification. -/
theorem id_Higgs2025 : YMEP.Ident.IsBest .boson ((125200 : ℚ) : ℝ) 178653 245285 := by
  refine YMEP.Ident.isBest_of_window _ _ 178653 245285 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_H2025 (q := 125200) (e := 9 / 10) (by decide +kernel)
    have h' : |YMEP.Ident.mPred .boson 245285 - ((125200 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_H2025_245287, fun _ => nb_H2025_245283⟩
    · exact ⟨fun _ => nb_H2025_245289, fun _ => nb_H2025_245281⟩
    · exact ⟨fun _ => nb_H2025_245291, fun _ => nb_H2025_245279⟩

theorem own_t2025 : Mem (YMEP.Ident.mPred .fermion 338071) (massStdB 338071 (deltaFreeB xiBall phiBall AFBall (const 0) 338071)) :=
  mem_mass_std t2025_mem (by decide +kernel)
theorem nb_t2025_338073 : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| < |YMEP.Ident.mPred .fermion 338073 - ((172560 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 338073 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338073) (by decide +kernel)) own_t2025 _ (by decide +kernel)
theorem nb_t2025_338069 : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| < |YMEP.Ident.mPred .fermion 338069 - ((172560 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 338069 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338069) (by decide +kernel)) own_t2025 _ (by decide +kernel)
theorem nb_t2025_338075 : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| < |YMEP.Ident.mPred .fermion 338075 - ((172560 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 338075 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338075) (by decide +kernel)) own_t2025 _ (by decide +kernel)
theorem nb_t2025_338067 : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| < |YMEP.Ident.mPred .fermion 338067 - ((172560 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 338067 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338067) (by decide +kernel)) own_t2025 _ (by decide +kernel)
theorem nb_t2025_338077 : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| < |YMEP.Ident.mPred .fermion 338077 - ((172560 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 338077 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338077) (by decide +kernel)) own_t2025 _ (by decide +kernel)
theorem nb_t2025_338065 : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| < |YMEP.Ident.mPred .fermion 338065 - ((172560 : ℚ) : ℝ)| :=
  YMEP.Ident.gt_of_balls (mem_mass_std (by rw [dsv_free 338065 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338065) (by decide +kernel)) own_t2025 _ (by decide +kernel)

/-- 2025 central value: `338071` is the nearest line in the same search family as the Table 3 identification. -/
theorem id_top2025 : YMEP.Ident.IsBest .fermion ((172560 : ℚ) : ℝ) 245111 338071 := by
  refine YMEP.Ident.isBest_of_window _ _ 245111 338071 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_t2025 (q := 172560) (e := 9 / 10) (by decide +kernel)
    have h' : |YMEP.Ident.mPred .fermion 338071 - ((172560 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_t2025_338073, fun _ => nb_t2025_338069⟩
    · exact ⟨fun _ => nb_t2025_338075, fun _ => nb_t2025_338067⟩
    · exact ⟨fun _ => nb_t2025_338077, fun _ => nb_t2025_338065⟩

/-- fermion branch, `w = 1/2`, `f = −1`: combined pull `−0.929` to three decimals. -/
theorem f33_half_z : |(YMEP.StrandEq.massV m0S false 33 .fermion - m0S / 2 - 16.88) / 0.05 - (-0.929)| ≤ 0.0005 := by
  have hm := f33_mass; have hu := YMEP.GhostCfg.mass_unit_enclosure
  have e : ∀ x : ℝ, x / 0.05 = 20 * x := fun x => by
    rw [show (0.05 : ℝ) = 1 / 20 by norm_num, div_div_eq_mul_div]; ring
  rw [abs_le] at hm hu; push_cast at hm; rw [e, abs_le]; constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]

/-- fermion branch, `w = 5/16`, `f = −1`: combined pull `+0.985` to three decimals. -/
theorem f33_fivesixteenths_z : |(YMEP.StrandEq.massV m0S false 33 .fermion - 5 * m0S / 16 - 16.88) / 0.05 - 0.985| ≤ 0.0005 := by
  have hm := f33_mass; have hu := YMEP.GhostCfg.mass_unit_enclosure
  have e : ∀ x : ℝ, x / 0.05 = 20 * x := fun x => by
    rw [show (0.05 : ℝ) = 1 / 20 by norm_num, div_div_eq_mul_div]; ring
  rw [abs_le] at hm hu; push_cast at hm; rw [e, abs_le]; constructor <;> linarith [hm.1, hm.2, hu.1, hu.2]

end YMEP.Audit4
