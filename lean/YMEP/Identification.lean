import YMEP.BallRows

/-!
# YMEP.Identification — the identification search as a function, with finite certificates for the 13 assignments (§6.1–§6.2)

Statements proved: `abs_delta_le_two`, `mPred_env`, `isBest_of_window`, and for each of the 12 primitive rows `id_<particle> : IsBest rep meas s N*`;
`charm_round` (`round(m_meas/(2m₀)) = 1247`), `charm_best`.
Not certified here: the identification margins (second-smallest distance over `σ_eff`);
-/

namespace YMEP.Ident

open YMEP.BA YMEP.BR YMEP.StrandEq Real

noncomputable def mPred (rep : Rep) (N : ℕ) : ℝ := massV m0S false N rep

theorem m0S_bounds : (0.5104 : ℝ) < m0S ∧ m0S < 0.5105 := by
  have h := mem_m0S
  have h1 : |m0S - (m0B.c : ℝ)| ≤ m0B.r := h
  have hq : (5104 / 10000 : ℚ) + m0B.r < m0B.c ∧ m0B.c + m0B.r < 5105 / 10000 := by decide +kernel
  have h2 : ((5104 / 10000 : ℚ) : ℝ) + m0B.r < m0B.c ∧ (m0B.c : ℝ) + m0B.r < ((5105 / 10000 : ℚ) : ℝ) := by
    exact_mod_cast hq
  rw [abs_le] at h1
  push_cast at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_delta_le_two (N : ℕ) (rep : Rep) (hN : 1 ≤ N) : |deltaSlipV false N rep| ≤ 2 := by
  unfold deltaSlipV
  simp only [Bool.false_eq_true, ite_false]
  split_ifs with h1 h2
  · subst h1
    obtain ⟨a, b⟩ := YMEP.Lepton.delta_bounds (R := YMEP.Lepton.Rstar) (YMEP.Lepton.Rstar_mem.1) (YMEP.Lepton.Rstar_mem.2)
    rw [abs_le]; constructor <;> linarith
  · have hα := YMEP.AlphaParams.alpha_bounds
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    have g1 := YMEP.AlphaParams.deltaPN_gt (α := YMEP.AlphaParams.alpha) (n := 10) (N := N) (by linarith [hα.1]) (by norm_num)
    have g2 := YMEP.AlphaParams.deltaPN_neg (α := YMEP.AlphaParams.alpha) (n := 10) (N := N) (by linarith [hα.1]) (by norm_num) hpos
    have p4 := Real.pi_lt_four
    unfold deltaPNv
    rw [abs_le]; constructor <;> nlinarith [hα.1, hα.2, Real.pi_pos]
  · exact deltaFree_abs_le_two N hN rep

theorem mPred_env (rep : Rep) {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) - 2) * m0S ≤ mPred rep N ∧ mPred rep N ≤ ((N : ℝ) + 2) * m0S := by
  have hm : 0 < m0S := by linarith [m0S_bounds.1]
  have hδ := abs_delta_le_two N rep hN
  have e : mPred rep N = m0S * |(N : ℝ) + deltaSlipV false N rep| := by
    unfold mPred massV; simp
  rw [e]
  have h1 : (N : ℝ) - 2 ≤ |(N : ℝ) + deltaSlipV false N rep| := by
    have := le_abs_self ((N : ℝ) + deltaSlipV false N rep)
    rw [abs_le] at hδ; linarith [hδ.1]
  have h2 : |(N : ℝ) + deltaSlipV false N rep| ≤ (N : ℝ) + 2 := by
    calc _ ≤ |(N : ℝ)| + |deltaSlipV false N rep| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (Nat.cast_nonneg N)]; linarith
  constructor
  · nlinarith
  · nlinarith

noncomputable def Nupper (s : ℕ) (meas : ℝ) : ℕ := max (s + 200) (⌊2 * meas / m0S⌋₊ + 20)

/-- the `N` visited by the search: lattice from `s`, no earlier `N'` exceeded `meas + 5 m₀` (the break test follows the update). -/
def Scanned (rep : Rep) (meas : ℝ) (s N : ℕ) : Prop :=
  s ≤ N ∧ N % 2 = s % 2 ∧ N ≤ Nupper s meas ∧
    ∀ M, s ≤ M → M % 2 = s % 2 → M < N → mPred rep M ≤ meas + 5 * m0S

def IsBest (rep : Rep) (meas : ℝ) (s Nst : ℕ) : Prop :=
  Scanned rep meas s Nst ∧
    ∀ N, Scanned rep meas s N → N ≠ Nst → |mPred rep Nst - meas| < |mPred rep N - meas|

theorem isBest_of_window (rep : Rep) (meas : ℝ) (s Nst : ℕ) (hs : 1 ≤ s) (hsN : s ≤ Nst)
    (hpar : Nst % 2 = s % 2) (ha : |mPred rep Nst - meas| < 1)
    (hnb : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      (s ≤ Nst + 2 * j → |mPred rep Nst - meas| < |mPred rep (Nst + 2 * j) - meas|) ∧
      (s + 2 * j ≤ Nst → |mPred rep Nst - meas| < |mPred rep (Nst - 2 * j) - meas|)) :
    IsBest rep meas s Nst := by
  obtain ⟨m1, m2⟩ := m0S_bounds
  have hN1 : 1 ≤ Nst := le_trans hs hsN
  obtain ⟨e1, e2⟩ := mPred_env rep hN1
  have ha' := ha
  rw [abs_lt] at ha
  have hNR : (1 : ℝ) ≤ Nst := by exact_mod_cast hN1
  refine ⟨⟨hsN, hpar, ?_, ?_⟩, ?_⟩
  · -- N* ≤ Nupper
    unfold Nupper
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    obtain ⟨c1, c2⟩ := hcon
    have hy : (⌊2 * meas / m0S⌋₊ : ℝ) + 1 > 2 * meas / m0S := Nat.lt_floor_add_one _
    have hc2 : ((⌊2 * meas / m0S⌋₊ : ℕ) : ℝ) + 21 ≤ Nst := by exact_mod_cast c2
    have hmeas : (Nst - 4 : ℝ) * m0S ≤ meas := by nlinarith [ha.1]
    have : (Nst - 4 : ℝ) * 2 ≤ 2 * meas / m0S := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    nlinarith
  · intro M hsM hMpar hMlt
    have hM1 : 1 ≤ M := le_trans hs hsM
    obtain ⟨f1, f2⟩ := mPred_env rep hM1
    have hM2 : M + 2 ≤ Nst := by omega
    have hM2' : (M : ℝ) + 2 ≤ Nst := by exact_mod_cast hM2
    nlinarith [ha.1, ha.2]
  · intro N hN hne
    obtain ⟨hsN', hpar', _, _⟩ := hN
    have hN1' : 1 ≤ N := le_trans hs hsN'
    obtain ⟨f1, f2⟩ := mPred_env rep hN1'
    have hpar2 : N % 2 = Nst % 2 := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hd : Nst < N + 8
      · obtain ⟨j, hj⟩ : ∃ j, Nst = N + 2 * j := ⟨(Nst - N) / 2, by omega⟩
        have hj1 : 1 ≤ j := by omega
        have hj3 : j ≤ 3 := by omega
        have := (hnb j hj1 hj3).2 (by omega)
        have e : Nst - 2 * j = N := by omega
        rwa [e] at this
      · have hd' : (N : ℝ) + 8 ≤ Nst := by exact_mod_cast (by omega : N + 8 ≤ Nst)
        have h3 : meas - mPred rep N > 1 := by nlinarith [ha.1, ha.2]
        have h4 : |mPred rep N - meas| ≥ meas - mPred rep N := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith [ha', h3, h4]
    · by_cases hd : N < Nst + 8
      · obtain ⟨j, hj⟩ : ∃ j, N = Nst + 2 * j := ⟨(N - Nst) / 2, by omega⟩
        have hj1 : 1 ≤ j := by omega
        have hj3 : j ≤ 3 := by omega
        have := (hnb j hj1 hj3).1 (by omega)
        rwa [← hj] at this
      · have hd' : (Nst : ℝ) + 8 ≤ N := by exact_mod_cast (by omega : Nst + 8 ≤ N)
        have h3 : mPred rep N - meas > 1 := by nlinarith [ha.1, ha.2]
        have h4 : |mPred rep N - meas| ≥ mPred rep N - meas := le_abs_self _
        linarith [ha', h3, h4]

theorem gt_of_balls {x y : ℝ} {X Y : Ball} (hx : Mem x X) (hy : Mem y Y) (t : ℚ)
    (h : |Y.c - t| + Y.r < |X.c - t| - X.r) : |y - t| < |x - t| := by
  have h1 : |x - (X.c : ℝ)| ≤ X.r := hx
  have h2 : |y - (Y.c : ℝ)| ≤ Y.r := hy
  have h3 : |(Y.c : ℝ) - t| + Y.r < |(X.c : ℝ) - t| - X.r := by exact_mod_cast h
  have a1 : |(X.c : ℝ) - t| ≤ |x - t| + |x - X.c| := by
    calc _ = |(x - t) - (x - X.c)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have a2 : |y - t| ≤ |(Y.c : ℝ) - t| + |y - Y.c| := by
    calc _ = |((Y.c : ℝ) - t) + (y - Y.c)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

theorem own_electron_mass : Mem (mPred .fermion 1) (massStdB 1 (deltaEB)) :=
  mem_mass_std electron_mem (by decide +kernel)

theorem nb_electron_3 : |mPred .fermion 1 - ((51099895/10^8 : ℚ) : ℝ)| < |mPred .fermion 3 - ((51099895/10^8 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3) (by decide +kernel)) own_electron_mass _ (by decide +kernel)

theorem nb_electron_5 : |mPred .fermion 1 - ((51099895/10^8 : ℚ) : ℝ)| < |mPred .fermion 5 - ((51099895/10^8 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_five]; exact mem_pnv) (by decide +kernel)) own_electron_mass _ (by decide +kernel)

theorem nb_electron_7 : |mPred .fermion 1 - ((51099895/10^8 : ℚ) : ℝ)| < |mPred .fermion 7 - ((51099895/10^8 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 7 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 7) (by decide +kernel)) own_electron_mass _ (by decide +kernel)

theorem id_electron : IsBest .fermion ((51099895/10^8 : ℚ) : ℝ) 1 1 := by
  refine isBest_of_window _ _ 1 1 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_electron_mass (q := 51099895/10^8) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 1 - ((51099895/10^8 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_electron_3, fun h => by omega⟩
    · exact ⟨fun _ => nb_electron_5, fun h => by omega⟩
    · exact ⟨fun _ => nb_electron_7, fun h => by omega⟩

theorem own_up_mass : Mem (mPred .fermion 5) (massStdB 5 (pnB 5)) :=
  mem_mass_std up_mem (by decide +kernel)

theorem nb_up_7 : |mPred .fermion 5 - ((216/100 : ℚ) : ℝ)| < |mPred .fermion 7 - ((216/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 7 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 7) (by decide +kernel)) own_up_mass _ (by decide +kernel)

theorem nb_up_3 : |mPred .fermion 5 - ((216/100 : ℚ) : ℝ)| < |mPred .fermion 3 - ((216/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3) (by decide +kernel)) own_up_mass _ (by decide +kernel)

theorem nb_up_9 : |mPred .fermion 5 - ((216/100 : ℚ) : ℝ)| < |mPred .fermion 9 - ((216/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 9 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 9) (by decide +kernel)) own_up_mass _ (by decide +kernel)

theorem nb_up_11 : |mPred .fermion 5 - ((216/100 : ℚ) : ℝ)| < |mPred .fermion 11 - ((216/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 11 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 11) (by decide +kernel)) own_up_mass _ (by decide +kernel)

theorem id_up : IsBest .fermion ((216/100 : ℚ) : ℝ) 3 5 := by
  refine isBest_of_window _ _ 3 5 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_up_mass (q := 216/100) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 5 - ((216/100 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_up_7, fun _ => nb_up_3⟩
    · exact ⟨fun _ => nb_up_9, fun h => by omega⟩
    · exact ⟨fun _ => nb_up_11, fun h => by omega⟩

theorem own_down_mass : Mem (mPred .fermion 9) (massStdB 9 (deltaFreeB xiBall phiBall AFBall (const 0) 9)) :=
  mem_mass_std down_mem (by decide +kernel)

theorem nb_down_11 : |mPred .fermion 9 - ((470/100 : ℚ) : ℝ)| < |mPred .fermion 11 - ((470/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 11 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 11) (by decide +kernel)) own_down_mass _ (by decide +kernel)

theorem nb_down_7 : |mPred .fermion 9 - ((470/100 : ℚ) : ℝ)| < |mPred .fermion 7 - ((470/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 7 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 7) (by decide +kernel)) own_down_mass _ (by decide +kernel)

theorem nb_down_13 : |mPred .fermion 9 - ((470/100 : ℚ) : ℝ)| < |mPred .fermion 13 - ((470/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 13 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 13) (by decide +kernel)) own_down_mass _ (by decide +kernel)

theorem nb_down_15 : |mPred .fermion 9 - ((470/100 : ℚ) : ℝ)| < |mPred .fermion 15 - ((470/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 15 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 15) (by decide +kernel)) own_down_mass _ (by decide +kernel)

theorem id_down : IsBest .fermion ((470/100 : ℚ) : ℝ) 7 9 := by
  refine isBest_of_window _ _ 7 9 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_down_mass (q := 470/100) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 9 - ((470/100 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_down_11, fun _ => nb_down_7⟩
    · exact ⟨fun _ => nb_down_13, fun h => by omega⟩
    · exact ⟨fun _ => nb_down_15, fun h => by omega⟩

theorem own_strange_mass : Mem (mPred .fermion 183) (massStdB 183 (deltaFreeB xiBall phiBall AFBall (const 0) 183)) :=
  mem_mass_std strange_mem (by decide +kernel)

theorem nb_strange_185 : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| < |mPred .fermion 185 - ((935/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 185 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 185) (by decide +kernel)) own_strange_mass _ (by decide +kernel)

theorem nb_strange_181 : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| < |mPred .fermion 181 - ((935/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 181 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 181) (by decide +kernel)) own_strange_mass _ (by decide +kernel)

theorem nb_strange_187 : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| < |mPred .fermion 187 - ((935/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 187 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 187) (by decide +kernel)) own_strange_mass _ (by decide +kernel)

theorem nb_strange_179 : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| < |mPred .fermion 179 - ((935/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 179 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 179) (by decide +kernel)) own_strange_mass _ (by decide +kernel)

theorem nb_strange_189 : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| < |mPred .fermion 189 - ((935/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 189 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 189) (by decide +kernel)) own_strange_mass _ (by decide +kernel)

theorem nb_strange_177 : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| < |mPred .fermion 177 - ((935/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 177 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 177) (by decide +kernel)) own_strange_mass _ (by decide +kernel)

theorem id_strange : IsBest .fermion ((935/10 : ℚ) : ℝ) 11 183 := by
  refine isBest_of_window _ _ 11 183 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_strange_mass (q := 935/10) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 183 - ((935/10 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_strange_185, fun _ => nb_strange_181⟩
    · exact ⟨fun _ => nb_strange_187, fun _ => nb_strange_179⟩
    · exact ⟨fun _ => nb_strange_189, fun _ => nb_strange_177⟩

theorem own_muon_mass : Mem (mPred .fermion 207) (massStdB 207 (deltaFreeB xiBall phiBall AFBall (const 0) 207)) :=
  mem_mass_std muon_mem (by decide +kernel)

theorem nb_muon_209 : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| < |mPred .fermion 209 - ((1056583745/10^7 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 209 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 209) (by decide +kernel)) own_muon_mass _ (by decide +kernel)

theorem nb_muon_205 : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| < |mPred .fermion 205 - ((1056583745/10^7 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 205 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 205) (by decide +kernel)) own_muon_mass _ (by decide +kernel)

theorem nb_muon_211 : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| < |mPred .fermion 211 - ((1056583745/10^7 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 211 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 211) (by decide +kernel)) own_muon_mass _ (by decide +kernel)

theorem nb_muon_203 : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| < |mPred .fermion 203 - ((1056583745/10^7 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 203 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 203) (by decide +kernel)) own_muon_mass _ (by decide +kernel)

theorem nb_muon_213 : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| < |mPred .fermion 213 - ((1056583745/10^7 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 213 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 213) (by decide +kernel)) own_muon_mass _ (by decide +kernel)

theorem nb_muon_201 : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| < |mPred .fermion 201 - ((1056583745/10^7 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 201 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 201) (by decide +kernel)) own_muon_mass _ (by decide +kernel)

theorem id_muon : IsBest .fermion ((1056583745/10^7 : ℚ) : ℝ) 185 207 := by
  refine isBest_of_window _ _ 185 207 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_muon_mass (q := 1056583745/10^7) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 207 - ((1056583745/10^7 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_muon_209, fun _ => nb_muon_205⟩
    · exact ⟨fun _ => nb_muon_211, fun _ => nb_muon_203⟩
    · exact ⟨fun _ => nb_muon_213, fun _ => nb_muon_201⟩

theorem own_tau_mass : Mem (mPred .fermion 3481) (massStdB 3481 (deltaFreeB xiBall phiBall AFBall (const 0) 3481)) :=
  mem_mass_std tau_mem (by decide +kernel)

theorem nb_tau_3483 : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| < |mPred .fermion 3483 - ((177693/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3483 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3483) (by decide +kernel)) own_tau_mass _ (by decide +kernel)

theorem nb_tau_3479 : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| < |mPred .fermion 3479 - ((177693/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3479 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3479) (by decide +kernel)) own_tau_mass _ (by decide +kernel)

theorem nb_tau_3485 : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| < |mPred .fermion 3485 - ((177693/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3485 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3485) (by decide +kernel)) own_tau_mass _ (by decide +kernel)

theorem nb_tau_3477 : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| < |mPred .fermion 3477 - ((177693/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3477 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3477) (by decide +kernel)) own_tau_mass _ (by decide +kernel)

theorem nb_tau_3487 : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| < |mPred .fermion 3487 - ((177693/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3487 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3487) (by decide +kernel)) own_tau_mass _ (by decide +kernel)

theorem nb_tau_3475 : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| < |mPred .fermion 3475 - ((177693/100 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 3475 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 3475) (by decide +kernel)) own_tau_mass _ (by decide +kernel)

theorem id_tau : IsBest .fermion ((177693/100 : ℚ) : ℝ) 1249 3481 := by
  refine isBest_of_window _ _ 1249 3481 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_tau_mass (q := 177693/100) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 3481 - ((177693/100 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_tau_3483, fun _ => nb_tau_3479⟩
    · exact ⟨fun _ => nb_tau_3485, fun _ => nb_tau_3477⟩
    · exact ⟨fun _ => nb_tau_3487, fun _ => nb_tau_3475⟩

theorem own_glueball_mass : Mem (mPred .boson 4644) (massStdB 4644 (deltaFreeB xiBall phiBall AFBall secBosonB 4644)) :=
  mem_mass_std glueball_mem (by decide +kernel)

theorem nb_glueball_4646 : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| < |mPred .boson 4646 - ((2370 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 4646 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4646) (by decide +kernel)) own_glueball_mass _ (by decide +kernel)

theorem nb_glueball_4642 : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| < |mPred .boson 4642 - ((2370 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 4642 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4642) (by decide +kernel)) own_glueball_mass _ (by decide +kernel)

theorem nb_glueball_4648 : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| < |mPred .boson 4648 - ((2370 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 4648 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4648) (by decide +kernel)) own_glueball_mass _ (by decide +kernel)

theorem nb_glueball_4640 : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| < |mPred .boson 4640 - ((2370 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 4640 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4640) (by decide +kernel)) own_glueball_mass _ (by decide +kernel)

theorem nb_glueball_4650 : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| < |mPred .boson 4650 - ((2370 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 4650 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4650) (by decide +kernel)) own_glueball_mass _ (by decide +kernel)

theorem nb_glueball_4638 : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| < |mPred .boson 4638 - ((2370 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 4638 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 4638) (by decide +kernel)) own_glueball_mass _ (by decide +kernel)

theorem id_glueball : IsBest .boson ((2370 : ℚ) : ℝ) 3484 4644 := by
  refine isBest_of_window _ _ 3484 4644 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_glueball_mass (q := 2370) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .boson 4644 - ((2370 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_glueball_4646, fun _ => nb_glueball_4642⟩
    · exact ⟨fun _ => nb_glueball_4648, fun _ => nb_glueball_4640⟩
    · exact ⟨fun _ => nb_glueball_4650, fun _ => nb_glueball_4638⟩

theorem own_bottom_mass : Mem (mPred .fermion 8195) (massStdB 8195 (deltaFreeB xiBall phiBall AFBall (const 0) 8195)) :=
  mem_mass_std bottom_mem (by decide +kernel)

theorem nb_bottom_8197 : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| < |mPred .fermion 8197 - ((4183 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 8197 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8197) (by decide +kernel)) own_bottom_mass _ (by decide +kernel)

theorem nb_bottom_8193 : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| < |mPred .fermion 8193 - ((4183 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 8193 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8193) (by decide +kernel)) own_bottom_mass _ (by decide +kernel)

theorem nb_bottom_8199 : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| < |mPred .fermion 8199 - ((4183 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 8199 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8199) (by decide +kernel)) own_bottom_mass _ (by decide +kernel)

theorem nb_bottom_8191 : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| < |mPred .fermion 8191 - ((4183 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 8191 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8191) (by decide +kernel)) own_bottom_mass _ (by decide +kernel)

theorem nb_bottom_8201 : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| < |mPred .fermion 8201 - ((4183 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 8201 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8201) (by decide +kernel)) own_bottom_mass _ (by decide +kernel)

theorem nb_bottom_8189 : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| < |mPred .fermion 8189 - ((4183 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 8189 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 8189) (by decide +kernel)) own_bottom_mass _ (by decide +kernel)

theorem id_bottom : IsBest .fermion ((4183 : ℚ) : ℝ) 4647 8195 := by
  refine isBest_of_window _ _ 4647 8195 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_bottom_mass (q := 4183) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 8195 - ((4183 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_bottom_8197, fun _ => nb_bottom_8193⟩
    · exact ⟨fun _ => nb_bottom_8199, fun _ => nb_bottom_8191⟩
    · exact ⟨fun _ => nb_bottom_8201, fun _ => nb_bottom_8189⟩

theorem own_W_mass : Mem (mPred .boson 157455) (massStdB 157455 (deltaFreeB xiBall phiBall AFBall secBosonB 157455)) :=
  mem_mass_std W_mem (by decide +kernel)

theorem nb_W_157457 : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| < |mPred .boson 157457 - ((803692/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 157457 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157457) (by decide +kernel)) own_W_mass _ (by decide +kernel)

theorem nb_W_157453 : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| < |mPred .boson 157453 - ((803692/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 157453 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157453) (by decide +kernel)) own_W_mass _ (by decide +kernel)

theorem nb_W_157459 : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| < |mPred .boson 157459 - ((803692/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 157459 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157459) (by decide +kernel)) own_W_mass _ (by decide +kernel)

theorem nb_W_157451 : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| < |mPred .boson 157451 - ((803692/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 157451 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157451) (by decide +kernel)) own_W_mass _ (by decide +kernel)

theorem nb_W_157461 : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| < |mPred .boson 157461 - ((803692/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 157461 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157461) (by decide +kernel)) own_W_mass _ (by decide +kernel)

theorem nb_W_157449 : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| < |mPred .boson 157449 - ((803692/10 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 157449 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 157449) (by decide +kernel)) own_W_mass _ (by decide +kernel)

theorem id_W : IsBest .boson ((803692/10 : ℚ) : ℝ) 8197 157455 := by
  refine isBest_of_window _ _ 8197 157455 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_W_mass (q := 803692/10) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .boson 157455 - ((803692/10 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_W_157457, fun _ => nb_W_157453⟩
    · exact ⟨fun _ => nb_W_157459, fun _ => nb_W_157451⟩
    · exact ⟨fun _ => nb_W_157461, fun _ => nb_W_157449⟩

theorem own_Z_mass : Mem (mPred .boson 178651) (massStdB 178651 (deltaFreeB xiBall phiBall AFBall secBosonB 178651)) :=
  mem_mass_std Z_mem (by decide +kernel)

theorem nb_Z_178653 : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| < |mPred .boson 178653 - ((91188 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 178653 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178653) (by decide +kernel)) own_Z_mass _ (by decide +kernel)

theorem nb_Z_178649 : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| < |mPred .boson 178649 - ((91188 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 178649 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178649) (by decide +kernel)) own_Z_mass _ (by decide +kernel)

theorem nb_Z_178655 : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| < |mPred .boson 178655 - ((91188 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 178655 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178655) (by decide +kernel)) own_Z_mass _ (by decide +kernel)

theorem nb_Z_178647 : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| < |mPred .boson 178647 - ((91188 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 178647 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178647) (by decide +kernel)) own_Z_mass _ (by decide +kernel)

theorem nb_Z_178657 : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| < |mPred .boson 178657 - ((91188 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 178657 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178657) (by decide +kernel)) own_Z_mass _ (by decide +kernel)

theorem nb_Z_178645 : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| < |mPred .boson 178645 - ((91188 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 178645 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 178645) (by decide +kernel)) own_Z_mass _ (by decide +kernel)

theorem id_Z : IsBest .boson ((91188 : ℚ) : ℝ) 157457 178651 := by
  refine isBest_of_window _ _ 157457 178651 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_Z_mass (q := 91188) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .boson 178651 - ((91188 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_Z_178653, fun _ => nb_Z_178649⟩
    · exact ⟨fun _ => nb_Z_178655, fun _ => nb_Z_178647⟩
    · exact ⟨fun _ => nb_Z_178657, fun _ => nb_Z_178645⟩

theorem own_Higgs_mass : Mem (mPred .boson 245109) (massStdB 245109 (deltaFreeB xiBall phiBall AFBall secBosonB 245109)) :=
  mem_mass_std Higgs_mem (by decide +kernel)

theorem nb_Higgs_245111 : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| < |mPred .boson 245111 - ((125110 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 245111 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245111) (by decide +kernel)) own_Higgs_mass _ (by decide +kernel)

theorem nb_Higgs_245107 : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| < |mPred .boson 245107 - ((125110 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 245107 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245107) (by decide +kernel)) own_Higgs_mass _ (by decide +kernel)

theorem nb_Higgs_245113 : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| < |mPred .boson 245113 - ((125110 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 245113 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245113) (by decide +kernel)) own_Higgs_mass _ (by decide +kernel)

theorem nb_Higgs_245105 : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| < |mPred .boson 245105 - ((125110 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 245105 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245105) (by decide +kernel)) own_Higgs_mass _ (by decide +kernel)

theorem nb_Higgs_245115 : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| < |mPred .boson 245115 - ((125110 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 245115 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245115) (by decide +kernel)) own_Higgs_mass _ (by decide +kernel)

theorem nb_Higgs_245103 : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| < |mPred .boson 245103 - ((125110 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 245103 .boson (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_secBoson 245103) (by decide +kernel)) own_Higgs_mass _ (by decide +kernel)

theorem id_Higgs : IsBest .boson ((125110 : ℚ) : ℝ) 178653 245109 := by
  refine isBest_of_window _ _ 178653 245109 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_Higgs_mass (q := 125110) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .boson 245109 - ((125110 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_Higgs_245111, fun _ => nb_Higgs_245107⟩
    · exact ⟨fun _ => nb_Higgs_245113, fun _ => nb_Higgs_245105⟩
    · exact ⟨fun _ => nb_Higgs_245115, fun _ => nb_Higgs_245103⟩

theorem own_top_mass : Mem (mPred .fermion 338091) (massStdB 338091 (deltaFreeB xiBall phiBall AFBall (const 0) 338091)) :=
  mem_mass_std top_mem (by decide +kernel)

theorem nb_top_338093 : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| < |mPred .fermion 338093 - ((172570 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 338093 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338093) (by decide +kernel)) own_top_mass _ (by decide +kernel)

theorem nb_top_338089 : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| < |mPred .fermion 338089 - ((172570 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 338089 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338089) (by decide +kernel)) own_top_mass _ (by decide +kernel)

theorem nb_top_338095 : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| < |mPred .fermion 338095 - ((172570 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 338095 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338095) (by decide +kernel)) own_top_mass _ (by decide +kernel)

theorem nb_top_338087 : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| < |mPred .fermion 338087 - ((172570 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 338087 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338087) (by decide +kernel)) own_top_mass _ (by decide +kernel)

theorem nb_top_338097 : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| < |mPred .fermion 338097 - ((172570 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 338097 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338097) (by decide +kernel)) own_top_mass _ (by decide +kernel)

theorem nb_top_338085 : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| < |mPred .fermion 338085 - ((172570 : ℚ) : ℝ)| :=
  gt_of_balls (mem_mass_std (by rw [dsv_free 338085 .fermion (by norm_num) (by decide +kernel)]; exact mem_deltaFree mem_sectorF 338085) (by decide +kernel)) own_top_mass _ (by decide +kernel)

theorem id_top : IsBest .fermion ((172570 : ℚ) : ℝ) 245111 338091 := by
  refine isBest_of_window _ _ 245111 338091 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · have h := bound_of_mem own_top_mass (q := 172570) (e := 9 / 10) (by decide +kernel)
    have h' : |mPred .fermion 338091 - ((172570 : ℚ) : ℝ)| ≤ (((9 / 10 : ℚ)) : ℝ) := h
    have h9 : (((9 / 10 : ℚ)) : ℝ) < 1 := by norm_num
    exact_mod_cast lt_of_le_of_lt h' h9
  · intro j hj1 hj3
    interval_cases j
    · exact ⟨fun _ => nb_top_338093, fun _ => nb_top_338089⟩
    · exact ⟨fun _ => nb_top_338095, fun _ => nb_top_338087⟩
    · exact ⟨fun _ => nb_top_338097, fun _ => nb_top_338085⟩

/-! ### Charm: breather lines `2 N m₀`, window `round(m_meas/2m₀) ± 20` -/

theorem charm_round : round (1273 / (2 * m0S)) = 1247 := by
  obtain ⟨m1, m2⟩ := m0S_bounds
  have h1 : (1246.5 : ℝ) ≤ 1273 / (2 * m0S) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h2 : 1273 / (2 * m0S) < (1247.5 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem charm_best : ∀ N : ℕ, N % 2 = 1 → 1227 ≤ N → N ≤ 1267 → N ≠ 1247 →
    |2 * (1247 : ℝ) * m0S - 1273| < |2 * (N : ℝ) * m0S - 1273| := by
  intro N hodd h1 h2 hne
  obtain ⟨m1, m2⟩ := m0S_bounds
  have hown : |YMEP.StrandEq.massV m0S true 1247 .fermion - 1273| ≤ 41 / 10000 := by
    have h := bound_of_mem (mem_mass_breather 1247 .fermion) (q := 1273) (e := 41 / 10000) (by decide +kernel)
    have h' : |YMEP.StrandEq.massV m0S true 1247 .fermion - ((1273 : ℚ) : ℝ)| ≤ (((41 / 10000 : ℚ)) : ℝ) := h
    push_cast at h'
    exact h'
  have e : YMEP.StrandEq.massV m0S true 1247 .fermion = 2 * (1247 : ℝ) * m0S := by
    simp [YMEP.StrandEq.massV]
  rw [e] at hown
  have hown' := hown
  have hN : (N : ℝ) ≤ 1245 ∨ 1249 ≤ (N : ℝ) := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left; exact_mod_cast (by omega : N ≤ 1245)
    · right; exact_mod_cast (by omega : 1249 ≤ N)
  rw [abs_le] at hown
  have key : (41 / 10000 : ℝ) < |2 * (N : ℝ) * m0S - 1273| := by
    rcases hN with hN | hN
    · rw [lt_abs]; right; nlinarith [hown.1, hown.2]
    · rw [lt_abs]; left; nlinarith [hown.1, hown.2]
  exact lt_of_le_of_lt hown' key

end YMEP.Ident
