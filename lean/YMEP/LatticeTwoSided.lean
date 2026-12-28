import YMEP.LatticeAdmissibility

/-!
# Two-sided matching for the original finite chain

RSSET: Estep–Holst–Mikulencak, §§2–4,
https://ccom.ucsd.edu/~mholst/pubs/dist/EHM2001.pdf . Transfer the
residual/reconstruction stability structure already verified in
LatticeResidual to both orientations. All physical scales are local.
Reflect the actual affine-cell residual, not the left-sampled original
energy. No reflected minimizer or symmetry of a configuration is assumed.
-/

namespace YMEP.LatticeTwoSided

open Real Finset Filter
open scoped Topology

theorem force_reflection (a : ℝ) :
    YMEP.KinkResidual.force (2 * π - a) = YMEP.KinkResidual.force a := by
  unfold YMEP.KinkResidual.force
  rw [show (2 * π - a) / 2 = π - a / 2 by ring, sin_pi_sub]

/-- Exact reflection of a continuum cell; valid even when its endpoints
are outside the vacuum interval. -/
theorem cellDefect_reflection (g h a b : ℝ) :
    YMEP.LatticeResidual.cellDefect g h (2 * π - b) (2 * π - a) =
      YMEP.LatticeResidual.cellDefect g h a b := by
  have ha : ∀ t : ℝ,
      YMEP.LatticeContinuum.affine (2 * π - b) (2 * π - a) t =
        2 * π - YMEP.LatticeContinuum.affine a b (1 - t) := by
    intro t
    unfold YMEP.LatticeContinuum.affine
    ring
  have hv : ((2 * π - a) - (2 * π - b)) / h = (b - a) / h := by ring
  unfold YMEP.LatticeResidual.cellDefect
  simp_rw [ha, hv, YMEP.KinkResidual.residual, force_reflection]
  apply congrArg (fun z : ℝ => h * z)
  simpa using intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (sqrt g * ((b - a) / h) -
      YMEP.KinkResidual.force (YMEP.LatticeContinuum.affine a b t)) ^ 2)
    (a := 0) (b := 1) 1

/-- The reversed residual is precisely the residual of the corresponding
original subchain. Truncated natural subtraction is only used within m≤k. -/
theorem reversed_defect (g h : ℝ) (u : ℕ → ℝ) (k m : ℕ) (hm : m ≤ k) :
    YMEP.LatticeResidual.chainDefect g (fun _ : Fin m => h)
        (fun i => 2 * π - u (k - i)) =
      YMEP.LatticeResidual.chainDefect g (fun _ : Fin m => h)
        (fun i => u (k - m + i)) := by
  unfold YMEP.LatticeResidual.chainDefect
  rw [Fin.sum_univ_eq_sum_range (fun i => YMEP.LatticeResidual.cellDefect g h
    (2 * π - u (k - i)) (2 * π - u (k - (i + 1)))),
    Fin.sum_univ_eq_sum_range (fun i => YMEP.LatticeResidual.cellDefect g h
      (u (k - m + i)) (u (k - m + (i + 1))))]
  simp_rw [cellDefect_reflection]
  rw [← sum_range_reflect (fun i => YMEP.LatticeResidual.cellDefect g h
    (u (k - m + i)) (u (k - m + (i + 1)))) m]
  apply sum_congr rfl
  intro i hi
  have hi' : i < m := mem_range.mp hi
  congr 2 <;> omega

/-- The left estimate uses the original whole-chain residual, whose bound
comes from the original energy and the original recovery comparison. -/
theorem left_profile_bound {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (u : ℕ → ℝ)
    (k m n : ℕ) (hm : m ≤ k) (hk : k ≤ n) :
    (u (k - m) - YMEP.KinkVariational.profile g (-((m : ℝ) * h))) ^ 2 ≤
      exp (YMEP.KinkResidual.growth g * ((m : ℝ) * h)) *
        ((u k - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
          (fun _ : Fin n => h) u / sqrt g) := by
  have he := YMEP.LatticeResidual.nodal_profile_bound hg (fun _ => h)
    (fun i => 2 * π - u (k - i)) (fun _ => hh) m
  have hp : YMEP.LatticeResidual.position (fun _ => h) m = (m : ℝ) * h := by
    simp [YMEP.LatticeResidual.position]
  rw [hp, reversed_defect g h u k m hm] at he
  simp only [Nat.sub_zero] at he
  have hd := YMEP.LatticeAdmissibility.shifted_defect_le (g := g) hh.le u (k - m) m n
    (by omega)
  rw [YMEP.KinkResidual.profile_reflection]
  have hsq : (2 * π - u (k - m) - YMEP.KinkVariational.profile g ((m : ℝ) * h)) ^ 2 =
      (u (k - m) - (2 * π - YMEP.KinkVariational.profile g ((m : ℝ) * h))) ^ 2 := by ring
  have hc : (2 * π - u k - π) ^ 2 = (u k - π) ^ 2 := by ring
  rw [hsq, hc] at he
  exact he.trans (by gcongr)

/-- A single bound for every node on either side of any chosen centre. -/
theorem two_sided_profile_bound {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (u : ℕ → ℝ)
    (k i n : ℕ) (hk : k ≤ n) (hi : i ≤ n) :
    (u i - YMEP.KinkVariational.profile g (((i : ℝ) - k) * h)) ^ 2 ≤
      exp (YMEP.KinkResidual.growth g * |((i : ℝ) - k) * h|) *
        ((u k - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
          (fun _ : Fin n => h) u / sqrt g) := by
  by_cases hki : k ≤ i
  · have he := YMEP.LatticeAdmissibility.centred_profile_bound hg hh u k (i - k) n (by omega)
    have hx : ((i : ℝ) - k) * h = ((i - k : ℕ) : ℝ) * h := by rw [Nat.cast_sub hki]
    have hx0 : 0 ≤ ((i - k : ℕ) : ℝ) * h := by positivity
    simpa only [Nat.add_sub_of_le hki, hx, abs_of_nonneg hx0] using he
  · have hik : i ≤ k := by omega
    have he := left_profile_bound hg hh u k (k - i) n (by omega) hk
    have hx : ((i : ℝ) - k) * h = -(((k - i : ℕ) : ℝ) * h) := by
      rw [Nat.cast_sub hik]
      ring
    have hx0 : 0 ≤ ((k - i : ℕ) : ℝ) * h := by positivity
    simpa only [Nat.sub_sub_self hik, hx, abs_neg, abs_of_nonneg hx0] using he

/-- The energy crossing supplies a two-sided estimate for every node. -/
theorem exists_selected_bound {g h B : ℝ} (hg : 0 < g) (hh : 0 < h)
    (u : ℕ → ℝ) (n : ℕ)
    (hB : YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h) u ≤ B)
    (h0 : u 0 < π) (hn : π ≤ u n) :
    ∃ k < n, ∀ i, i ≤ n →
      (u i - YMEP.KinkVariational.profile g (((i : ℝ) - k) * h)) ^ 2 ≤
        exp (YMEP.KinkResidual.growth g * |((i : ℝ) - k) * h|) *
          (2 * h * B / g + YMEP.LatticeResidual.chainDefect g
            (fun _ : Fin n => h) u / sqrt g) := by
  obtain ⟨k, hk, he⟩ := YMEP.LatticeAdmissibility.energy_selected_centre hg
    (show (0 : ℝ) ≤ 1 by norm_num) (fun _ : Fin n => h) (fun _ => hh)
    (fun _ => le_rfl) u hB h0 hn
  have hB0 : 0 ≤ B := (YMEP.LatticeCoercivity.energy_nonneg (fun _ : Fin n => h)
    (fun i => u i.val) (fun i => u (i.val + 1)) hg.le
    (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => hh)).trans hB
  have hs : (u k - π) ^ 2 ≤ 2 * h * B / g := by
    have hsq := (sq_le_sq₀ (abs_nonneg (u k - π)) (sqrt_nonneg (2 * h * B / g))).mpr he
    simpa only [sq_abs, Real.sq_sqrt (show 0 ≤ 2 * h * B / g by positivity)] using hsq
  refine ⟨k, hk, fun i hi => ?_⟩
  exact (two_sided_profile_bound hg hh u k i n hk.le hi).trans
    (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (exp_pos _).le)

/-- Uniform bound on all nodes of a covered compact window. -/
theorem compact_profile_bound {g h R ε : ℝ} (hg : 0 < g) (hh : 0 < h)
    (u : ℕ → ℝ) (k i n : ℕ) (hk : k ≤ n) (hi : i ≤ n)
    (hR : |((i : ℝ) - k) * h| ≤ R)
    (hε : (u k - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin n => h) u / sqrt g ≤ ε) :
    |u i - YMEP.KinkVariational.profile g (((i : ℝ) - k) * h)| ≤
      sqrt (exp (YMEP.KinkResidual.growth g * R) * ε) := by
  have hε0 : 0 ≤ ε := (add_nonneg (sq_nonneg _) (div_nonneg
    (YMEP.LatticeResidual.chainDefect_nonneg g _ u (fun _ => hh.le))
    (sqrt_nonneg g))).trans hε
  have hr : 0 ≤ YMEP.KinkResidual.growth g := by unfold YMEP.KinkResidual.growth; positivity
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (two_sided_profile_bound hg hh u k i n hk hi).trans
    ((mul_le_mul_of_nonneg_left hε (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hR hr)) hε0))

/-- Any varying node in a fixed covered two-sided window converges. -/
theorem compact_profile_convergence {g R : ℝ} (hg : 0 < g)
    (n k i : ℕ → ℕ) (h ε : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hk : ∀ j, k j ≤ n j) (hi : ∀ j, i j ≤ n j)
    (hR : ∀ j, |((i j : ℝ) - k j) * h j| ≤ R)
    (hε : ∀ j, (u j (k j) - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j)
    (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => u j (i j) -
      YMEP.KinkVariational.profile g (((i j : ℝ) - k j) * h j)) atTop (𝓝 0) := by
  have hl : Tendsto (fun j => sqrt (exp (YMEP.KinkResidual.growth g * R) * ε j))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      (by simpa using ht.const_mul (exp (YMEP.KinkResidual.growth g * R)))
  apply squeeze_zero_norm (fun j => ?_) hl
  rw [Real.norm_eq_abs]
  exact compact_profile_bound hg (hh j) (u j) (k j) (i j) (n j) (hk j) (hi j) (hR j) (hε j)

/-- The actual affine field inherits both-sided convergence, including
cells crossing the selected centre. Both endpoint positions are explicit. -/
theorem compact_affine_convergence {g R : ℝ} (hg : 0 < g)
    (n k i : ℕ → ℕ) (h ε t : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hk : ∀ j, k j ≤ n j) (hi : ∀ j, i j < n j)
    (hR0 : ∀ j, |((i j : ℝ) - k j) * h j| ≤ R)
    (hR1 : ∀ j, |(((i j + 1 : ℕ) : ℝ) - k j) * h j| ≤ R)
    (hε : ∀ j, (u j (k j) - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hmesh : Tendsto h atTop (𝓝 0))
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    Tendsto (fun j => YMEP.LatticeContinuum.affine (u j (i j)) (u j (i j + 1)) (t j) -
      YMEP.KinkVariational.profile g ((((i j : ℝ) - k j) + t j) * h j))
        atTop (𝓝 0) := by
  have ha := compact_profile_convergence hg n k i h ε u hh hk (fun j => (hi j).le)
    hR0 hε hεlim
  have hb := compact_profile_convergence hg n k (fun j => i j + 1) h ε u hh hk
    (fun j => hi j) hR1 hε hεlim
  have hnext : ∀ j, (((i j + 1 : ℕ) : ℝ) - k j) * h j =
      ((i j : ℝ) - k j) * h j + h j := by
    intro j
    push_cast
    ring
  have hb' : Tendsto (fun j => u j (i j + 1) - YMEP.KinkVariational.profile g
      (((i j : ℝ) - k j) * h j + h j)) atTop (𝓝 0) := by
    simpa only [hnext] using hb
  have he := YMEP.LatticeResidual.affine_profile_convergence hg h t
    (fun j => u j (i j)) (fun j => u j (i j + 1))
    (fun j => ((i j : ℝ) - k j) * h j) (fun j => (hh j).le) ht hmesh ha hb'
  have hpoint : ∀ j, ((i j : ℝ) - k j) * h j + h j * t j =
      (((i j : ℝ) - k j) + t j) * h j := by
    intro j
    ring
  simpa only [hpoint] using he

theorem profile_pos (g x : ℝ) : 0 < YMEP.KinkVariational.profile g x := by
  unfold YMEP.KinkVariational.profile YMEP.FK.kink
  positivity

theorem profile_lt_two_pi (g x : ℝ) : YMEP.KinkVariational.profile g x < 2 * π := by
  unfold YMEP.KinkVariational.profile YMEP.FK.kink
  linarith [arctan_lt_pi_div_two (exp (x / sqrt g))]

theorem profile_monotone {g : ℝ} (hg : 0 < g) :
    Monotone (YMEP.KinkVariational.profile g) := by
  intro a b hab
  unfold YMEP.KinkVariational.profile YMEP.FK.kink
  exact mul_le_mul_of_nonneg_left
    (arctan_strictMono.monotone (exp_le_exp.mpr
      (div_le_div_of_nonneg_right hab (sqrt_pos.mpr hg).le))) (by norm_num)

/-- Vacuum endpoint limits force both ends to escape every compact
physical window. Domain coverage is a conclusion, not an assumption. -/
theorem vacuum_endpoints_force_coverage {g : ℝ} (hg : 0 < g)
    (n k : ℕ → ℕ) (h ε : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hk : ∀ j, k j ≤ n j)
    (hε : ∀ j, (u j (k j) - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j)
    (ht : Tendsto ε atTop (𝓝 0))
    (hleft : Tendsto (fun j => u j 0) atTop (𝓝 0))
    (hright : Tendsto (fun j => u j (n j)) atTop (𝓝 (2 * π))) (R : ℝ) :
    ∀ᶠ j in atTop, R < (k j : ℝ) * h j ∧ R < ((n j : ℝ) - k j) * h j := by
  let δ := fun j => sqrt (exp (YMEP.KinkResidual.growth g * R) * ε j)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      (by simpa using ht.const_mul (exp (YMEP.KinkResidual.growth g * R)))
  have hl : ∀ᶠ j in atTop, |u j 0| + δ j < YMEP.KinkVariational.profile g (-R) := by
    apply ((hleft.abs.add hδ).eventually_lt_const (by simpa using profile_pos g (-R)))
  have hr : ∀ᶠ j in atTop, |u j (n j) - 2 * π| + δ j <
      2 * π - YMEP.KinkVariational.profile g R := by
    have hlim := (hright.sub (tendsto_const_nhds (x := 2 * π))).abs.add hδ
    apply hlim.eventually_lt_const
    simpa using sub_pos.mpr (profile_lt_two_pi g R)
  filter_upwards [hl, hr] with j hlj hrj
  constructor
  · by_contra hc
    have hc' : (k j : ℝ) * h j ≤ R := le_of_not_gt hc
    have hx : (((0 : ℕ) : ℝ) - k j) * h j = -((k j : ℝ) * h j) := by simp
    have hbound := compact_profile_bound (R := R) hg (hh j) (u j) (k j) 0 (n j) (hk j)
      (Nat.zero_le _) (by simpa [hx, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hh j).le)] using hc') (hε j)
    rw [hx] at hbound
    have hm := profile_monotone hg (show -R ≤ -((k j : ℝ) * h j) by linarith)
    have hab := abs_add_le (u j 0) (YMEP.KinkVariational.profile g (-((k j : ℝ) * h j)) - u j 0)
    rw [add_sub_cancel, abs_sub_comm (YMEP.KinkVariational.profile g _) (u j 0),
      abs_of_pos (profile_pos g _)] at hab
    dsimp [δ] at hlj
    linarith
  · by_contra hc
    have hc' : ((n j : ℝ) - k j) * h j ≤ R := le_of_not_gt hc
    have hx0 : 0 ≤ ((n j : ℝ) - k j) * h j :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hk j))) (hh j).le
    have hbound := compact_profile_bound (R := R) hg (hh j) (u j) (k j) (n j) (n j) (hk j)
      le_rfl (by rwa [abs_of_nonneg hx0]) (hε j)
    have hm := profile_monotone hg hc'
    have he := (abs_le.mp hbound).2
    have hv := (le_abs_self (2 * π - u j (n j)))
    rw [abs_sub_comm] at hv
    dsimp [δ] at hrj
    linarith

/-- Recovery comparison supplies a selected centre and a vanishing bound
for the full two-sided residual coefficient. Actual original minimizers
satisfy the comparison by LatticeAdmissibility.attained_chain_minimum. -/
theorem selected_recovery_control {g H : ℝ} (hg : 0 < g)
    (n : ℕ → ℕ) (h t L : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < 2 * sqrt g)
    (hH : ∀ j, h j ≤ H) (ht : ∀ j, 0 ≤ t j)
    (hL : ∀ j, YMEP.LatticeCoercivity.meshLength (fun _ : Fin (n j) => h j) ≤ L j)
    (hleft : ∀ j, u j 0 = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) 0)
    (hright : ∀ j, u j (n j) = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) (n j))
    (hcomp : ∀ j, YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j) (u j) ≤
      YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j)
        (YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j)))
    (hbelow : ∀ j, u j 0 < π) (habove : ∀ j, π ≤ u j (n j))
    (hmesh : Tendsto h atTop (𝓝 0))
    (hrefine : Tendsto (fun j => h j * sqrt
      (2 * L j * (8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H) / g)) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (ε : ℕ → ℝ), (∀ j, k j < n j) ∧
      (∀ j, (u j (k j) - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
        (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j) ∧
      Tendsto ε atTop (𝓝 0) := by
  let B := 8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H
  have hB : ∀ j, YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j) (u j) ≤ B := by
    intro j
    exact ((hcomp j).trans (YMEP.LatticeBogomolny.explicit_recovery_upper hg
      (hh j) (hsmall j) (ht j) (n j))).trans
      (add_le_add (YMEP.LatticeBogomolny.endpoint_cost_upper hg.le _ _)
        (YMEP.LatticeBogomolny.recovery_error_mono hg.le (hh j).le (hH j)))
  have hB0 : 0 ≤ B := (YMEP.LatticeCoercivity.energy_nonneg (fun _ : Fin (n 0) => h 0)
    (fun i => u 0 i.val) (fun i => u 0 (i.val + 1)) hg.le
    (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => hh 0)).trans (hB 0)
  choose k hk he using fun j => YMEP.LatticeAdmissibility.energy_selected_centre hg
    (show (0 : ℝ) ≤ 1 by norm_num) (fun _ : Fin (n j) => h j) (fun _ => hh j)
    (fun _ => le_rfl) (u j) (hB j) (hbelow j) (habove j)
  let d := fun j => 2 * YMEP.LatticeBogomolny.recoveryError g (h j) + h j * sqrt (2 * L j * B / g)
  let ε := fun j => 2 * h j * B / g + d j / sqrt g
  refine ⟨k, ε, hk, ?_, ?_⟩
  · intro j
    have hs : (u j (k j) - π) ^ 2 ≤ 2 * h j * B / g := by
      have hsq := (sq_le_sq₀ (abs_nonneg (u j (k j) - π))
        (sqrt_nonneg (2 * h j * B / g))).mpr (he j)
      have hhj := hh j
      simpa only [sq_abs, Real.sq_sqrt (show 0 ≤ 2 * h j * B / g by positivity)] using hsq
    have hd := YMEP.LatticeResidual.recovery_defect_bound hg (hh j) (hsmall j) (hH j) (ht j)
      (n j) (u j) (hL j) (hleft j) (hright j) (hcomp j)
    exact add_le_add hs (div_le_div_of_nonneg_right hd (sqrt_nonneg g))
  · have hdlim : Tendsto d atTop (𝓝 0) := by
      simpa [d, B] using ((YMEP.LatticeBogomolny.recovery_error_tendsto hmesh).const_mul 2).add hrefine
    simpa [ε] using ((((hmesh.const_mul 2).mul_const B).div_const g).add (hdlim.div_const (sqrt g)))

/-- The actual affine reconstruction in centred physical coordinates.
Its use on finite chains is justified by the proved domain coverage. -/
noncomputable def interpolant (h : ℝ) (u : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let y := x / h + k
  let i := Nat.floor y
  YMEP.LatticeContinuum.affine (u i) (u (i + 1)) (y - i)

/-- Every physical point in the interior of the finite-chain domain lies
in a genuine cell; the natural-number extension is not sampled there. -/
theorem interpolant_cell {h x : ℝ} (hh : 0 < h) (u : ℕ → ℝ) (k n : ℕ)
    (hl : -((k : ℝ) * h) ≤ x) (hr : x < ((n : ℝ) - k) * h) :
    ∃ (i : ℕ) (t : ℝ), i < n ∧ 0 ≤ t ∧ t ≤ 1 ∧
      x = (((i : ℝ) - k) + t) * h ∧
      interpolant h u k x = YMEP.LatticeContinuum.affine (u i) (u (i + 1)) t := by
  let y := x / h + k
  have hy : 0 ≤ y := by
    dsimp [y]
    have he : -(k : ℝ) ≤ x / h := (le_div_iff₀ hh).mpr (by linarith)
    linarith
  have hyn : y < n := by
    dsimp [y]
    have he : x / h < (n : ℝ) - k := (div_lt_iff₀ hh).mpr hr
    linarith
  refine ⟨Nat.floor y, y - (Nat.floor y : ℝ), (Nat.floor_lt hy).mpr hyn,
    sub_nonneg.mpr (Nat.floor_le hy), ?_, ?_, rfl⟩
  · linarith [Nat.lt_floor_add_one y]
  · dsimp [y]
    field_simp
    ring

/-- Quantitative uniform control of every reconstructed point in a
covered compact window, not only of chosen lattice nodes. -/
theorem interpolant_compact_bound {g h H R ε x : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hH : h ≤ H) (u : ℕ → ℝ) (k n : ℕ) (hk : k ≤ n)
    (hl : R < (k : ℝ) * h) (hr : R < ((n : ℝ) - k) * h) (hx : |x| ≤ R)
    (hε : (u k - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin n => h) u / sqrt g ≤ ε) :
    |interpolant h u k x - YMEP.KinkVariational.profile g x| ≤
      2 * sqrt (exp (YMEP.KinkResidual.growth g * (R + H)) * ε) + 2 / sqrt g * h := by
  obtain ⟨i, t, hi, ht0, ht1, he, hv⟩ := interpolant_cell (x := x) hh u k n
    (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  have hx0 : |((i : ℝ) - k) * h| ≤ R + H := by
    have hid : ((i : ℝ) - k) * h = x - h * t := by rw [he]; ring
    rw [hid]
    have ht : |h * t| ≤ H := by
      rw [abs_of_nonneg (mul_nonneg hh.le ht0)]
      exact (mul_le_of_le_one_right hh.le ht1).trans hH
    exact (abs_sub _ _).trans (add_le_add hx ht)
  have hx1 : |(((i + 1 : ℕ) : ℝ) - k) * h| ≤ R + H := by
    have hid : (((i + 1 : ℕ) : ℝ) - k) * h = x + h * (1 - t) := by
      rw [he]
      push_cast
      ring
    rw [hid]
    have ht : |h * (1 - t)| ≤ H := by
      rw [abs_of_nonneg (mul_nonneg hh.le (by linarith : 0 ≤ 1 - t))]
      exact (mul_le_of_le_one_right hh.le (by linarith : 1 - t ≤ 1)).trans hH
    exact (abs_add_le _ _).trans (add_le_add hx ht)
  have ha := compact_profile_bound hg hh u k i n hk hi.le hx0 hε
  have hb := compact_profile_bound hg hh u k (i + 1) n hk hi hx1 hε
  have hf := YMEP.LatticeResidual.affine_profile_bound hg hh.le ht0 ht1
    (u i) (u (i + 1)) (((i : ℝ) - k) * h)
  have hpos : ((i : ℝ) - k) * h + h = (((i + 1 : ℕ) : ℝ) - k) * h := by
    push_cast
    ring
  rw [hpos] at hf
  have harg : ((i : ℝ) - k) * h + h * t = x := by rw [he]; ring
  rw [harg, ← hv] at hf
  linarith

/-- Full compact convergence of the actual centred affine fields.
The same hypotheses prove domain coverage, so no independent coverage or
reflection symmetry is required. R is arbitrary and x may vary with j. -/
theorem full_compact_interpolant_convergence {g R : ℝ} (hg : 0 < g)
    (n k : ℕ → ℕ) (h ε x : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hk : ∀ j, k j ≤ n j)
    (hε : ∀ j, (u j (k j) - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hmesh : Tendsto h atTop (𝓝 0))
    (hleft : Tendsto (fun j => u j 0) atTop (𝓝 0))
    (hright : Tendsto (fun j => u j (n j)) atTop (𝓝 (2 * π)))
    (hx : ∀ j, |x j| ≤ R) :
    Tendsto (fun j => interpolant (h j) (u j) (k j) (x j) -
      YMEP.KinkVariational.profile g (x j)) atTop (𝓝 0) := by
  have hc := vacuum_endpoints_force_coverage hg n k h ε u hh hk hε hεlim hleft hright R
  have hH : ∀ᶠ j in atTop, h j ≤ 1 :=
    (hmesh.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).mono fun _ hj => hj.le
  have hl : Tendsto (fun j =>
      2 * sqrt (exp (YMEP.KinkResidual.growth g * (R + 1)) * ε j) + 2 / sqrt g * h j)
      atTop (𝓝 0) := by
    have hs : Tendsto (fun j => sqrt (exp (YMEP.KinkResidual.growth g * (R + 1)) * ε j))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
        (by simpa using hεlim.const_mul (exp (YMEP.KinkResidual.growth g * (R + 1))))
    simpa using (hs.const_mul 2).add (hmesh.const_mul (2 / sqrt g))
  apply squeeze_zero_norm' ?_ hl
  filter_upwards [hc, hH] with j hcj hHj
  rw [Real.norm_eq_abs]
  exact interpolant_compact_bound hg (hh j) hHj (u j) (k j) (n j) (hk j)
    hcj.1 hcj.2 (hx j) (hε j)

/-- The explicit recovery endpoints have the vacuum limits needed by the
coverage theorem. These limits are derived from t and the recurrence. -/
theorem recovery_endpoint_limits {g : ℝ} (n : ℕ → ℕ) (h t : ℕ → ℝ)
    (u : ℕ → ℕ → ℝ)
    (hleft : ∀ j, u j 0 = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) 0)
    (hright : ∀ j, u j (n j) = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) (n j))
    (ht0 : Tendsto t atTop (𝓝 0))
    (htop : Tendsto (fun j => t j * YMEP.LatticeBogomolny.recurrenceRatio g (h j) ^ n j) atTop atTop) :
    Tendsto (fun j => u j 0) atTop (𝓝 0) ∧
      Tendsto (fun j => u j (n j)) atTop (𝓝 (2 * π)) := by
  constructor
  · simpa only [hleft, YMEP.LatticeBogomolny.recurrenceProfile, pow_zero, mul_one,
      arctan_zero, mul_zero, Function.comp_apply] using
      ((continuous_arctan.tendsto 0).comp ht0).const_mul 4
  · simpa only [hright, YMEP.LatticeBogomolny.recurrenceProfile, Function.comp_apply,
      show (4 : ℝ) * (π / 2) = 2 * π by ring] using
      ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp htop).const_mul 4

/-- Full scalar-chain matching: the original recovery comparison and
vacuum/refinement data yield energy-selected centres, automatic coverage
and convergence of the actual affine fields on every compact window. -/
theorem recovery_full_matching {g H : ℝ} (hg : 0 < g)
    (n : ℕ → ℕ) (h t L : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < 2 * sqrt g)
    (hH : ∀ j, h j ≤ H) (ht : ∀ j, 0 ≤ t j)
    (hL : ∀ j, YMEP.LatticeCoercivity.meshLength (fun _ : Fin (n j) => h j) ≤ L j)
    (hleft : ∀ j, u j 0 = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) 0)
    (hright : ∀ j, u j (n j) = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) (n j))
    (hcomp : ∀ j, YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j) (u j) ≤
      YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j)
        (YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j)))
    (hbelow : ∀ j, u j 0 < π) (habove : ∀ j, π ≤ u j (n j))
    (hmesh : Tendsto h atTop (𝓝 0))
    (hrefine : Tendsto (fun j => h j * sqrt
      (2 * L j * (8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H) / g)) atTop (𝓝 0))
    (ht0 : Tendsto t atTop (𝓝 0))
    (htop : Tendsto (fun j => t j * YMEP.LatticeBogomolny.recurrenceRatio g (h j) ^ n j) atTop atTop) :
    ∃ k : ℕ → ℕ, (∀ j, k j < n j) ∧
      (∀ R : ℝ, ∀ᶠ j in atTop, R < (k j : ℝ) * h j ∧ R < ((n j : ℝ) - k j) * h j) ∧
      (∀ (R : ℝ) (x : ℕ → ℝ), (∀ j, |x j| ≤ R) →
        Tendsto (fun j => interpolant (h j) (u j) (k j) (x j) -
          YMEP.KinkVariational.profile g (x j)) atTop (𝓝 0)) := by
  obtain ⟨k, ε, hk, hε, hεlim⟩ := selected_recovery_control hg n h t L u hh hsmall hH ht
    hL hleft hright hcomp hbelow habove hmesh hrefine
  obtain ⟨hl, hr⟩ := recovery_endpoint_limits n h t u hleft hright ht0 htop
  refine ⟨k, hk, ?_, ?_⟩
  · intro R
    exact vacuum_endpoints_force_coverage hg n k h ε u hh (fun j => (hk j).le)
      hε hεlim hl hr R
  · intro R x hx
    exact full_compact_interpolant_convergence hg n k h ε x u hh (fun j => (hk j).le)
      hε hεlim hmesh hl hr hx

end YMEP.LatticeTwoSided
