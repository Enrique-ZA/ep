import YMEP.KinkResidual

/-!
# Original lattice action and its affine-field residual

RSSET sources: the Bogomolny primitive already retrieved for StrandEnergy;
Süli's finite-element construction (LatticeContinuum); Estep's residual
stability structure (KinkResidual). The calibration is integrated on each
actual affine cell; its endpoint costs telescope. The original quadratic
elastic term, full cosine potential and potential-quadrature discrepancy
are retained. A modified topological lattice is only an explicit recovery
competitor, as proved in LatticeBogomolny.
-/

namespace YMEP.LatticeResidual

open Real Finset MeasureTheory Filter
open scoped Topology

noncomputable def cellDefect (g h a b : ℝ) : ℝ :=
  h * ∫ t in (0 : ℝ)..1,
    YMEP.KinkResidual.residual g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h) ^ 2

noncomputable def chainDefect (g : ℝ) {n : ℕ} (h : Fin n → ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ i, cellDefect g (h i) (u i) (u (i.val + 1))

theorem affine_hasDeriv (a b t : ℝ) :
    HasDerivAt (YMEP.LatticeContinuum.affine a b) (b - a) t := by
  unfold YMEP.LatticeContinuum.affine
  convert (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul (b - a)) using 1 <;> first | rfl | ring

theorem cell_calibration {h : ℝ} (hh : h ≠ 0) (g a b : ℝ) :
    h * (∫ t in (0 : ℝ)..1,
      YMEP.StrandEnergy.calibration g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h)) =
        YMEP.LatticeBogomolny.endpointCost g a b := by
  have hc : Continuous (fun t => YMEP.StrandEnergy.calibration g
      (YMEP.LatticeContinuum.affine a b t) (b - a)) := by
    unfold YMEP.StrandEnergy.calibration YMEP.LatticeContinuum.affine
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => YMEP.StrandEnergy.calibration_primitive (g := g) (affine_hasDeriv a b t))
    (hc.intervalIntegrable 0 1)
  rw [← intervalIntegral.integral_const_mul]
  have he : ∀ t, h * YMEP.StrandEnergy.calibration g
      (YMEP.LatticeContinuum.affine a b t) ((b - a) / h) =
        YMEP.StrandEnergy.calibration g (YMEP.LatticeContinuum.affine a b t) (b - a) := by
    intro t
    unfold YMEP.StrandEnergy.calibration
    field_simp
  simp_rw [he]
  rw [hFTC]
  simp [YMEP.LatticeContinuum.affine, YMEP.LatticeBogomolny.endpointCost]
  ring

/-- Exact completion of the original interpolant, not the modified lattice. -/
theorem cell_residual_identity {g h : ℝ} (hg : 0 ≤ g) (hh : h ≠ 0) (a b : ℝ) :
    YMEP.LatticeContinuum.cellContinuum g 1 h a b =
      YMEP.LatticeBogomolny.endpointCost g a b + cellDefect g h a b / 2 := by
  have hr : Continuous (fun t =>
      YMEP.KinkResidual.residual g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h) ^ 2 / 2) := by
    unfold YMEP.KinkResidual.residual YMEP.KinkResidual.force YMEP.LatticeContinuum.affine
    fun_prop
  have hc : Continuous (fun t => YMEP.StrandEnergy.calibration g
      (YMEP.LatticeContinuum.affine a b t) ((b - a) / h)) := by
    unfold YMEP.StrandEnergy.calibration YMEP.LatticeContinuum.affine
    fun_prop
  unfold YMEP.LatticeContinuum.cellContinuum
  simp only [one_mul]
  change h * (∫ t in (0 : ℝ)..1, YMEP.StrandEnergy.density g
    (YMEP.LatticeContinuum.affine a b t) ((b - a) / h)) = _
  simp_rw [YMEP.StrandEnergy.completion_plus hg]
  change h * (∫ t in (0 : ℝ)..1,
    YMEP.KinkResidual.residual g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h) ^ 2 / 2 +
      YMEP.StrandEnergy.calibration g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h)) = _
  rw [intervalIntegral.integral_add (hr.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1),
    mul_add, intervalIntegral.integral_div, cell_calibration hh]
  unfold cellDefect
  ring

theorem cellDefect_nonneg {h : ℝ} (hh : 0 ≤ h) (g a b : ℝ) : 0 ≤ cellDefect g h a b := by
  unfold cellDefect
  apply mul_nonneg hh
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)

theorem chainDefect_nonneg {n : ℕ} (g : ℝ) (h : Fin n → ℝ) (u : ℕ → ℝ)
    (hh : ∀ i, 0 ≤ h i) : 0 ≤ chainDefect g h u := by
  exact sum_nonneg fun i _ => cellDefect_nonneg (hh i) g _ _

theorem chain_residual_identity {g : ℝ} (hg : 0 ≤ g) {n : ℕ}
    (h : Fin n → ℝ) (u : ℕ → ℝ) (hh : ∀ i, h i ≠ 0) :
    (∑ i : Fin n, YMEP.LatticeContinuum.cellContinuum g 1 (h i) (u i) (u (i.val + 1))) =
      YMEP.LatticeBogomolny.endpointCost g (u 0) (u n) + chainDefect g h u / 2 := by
  simp_rw [cell_residual_identity hg (hh _)]
  rw [sum_add_distrib, YMEP.LatticeBogomolny.endpoint_sum, ← sum_div]
  rfl

/-- The original energy controls the actual affine residual with the earlier
potential quadrature discrepancy explicitly retained. -/
theorem chain_defect_energy_bound {g mesh : ℝ} (hg : 0 ≤ g) {n : ℕ}
    (h : Fin n → ℝ) (u : ℕ → ℝ) (hh : ∀ i, 0 < h i) (hmax : ∀ i, h i ≤ mesh) :
    chainDefect g h u ≤ 2 * (YMEP.LatticeBogomolny.chainEnergy g h u -
      YMEP.LatticeBogomolny.endpointCost g (u 0) (u n)) +
        mesh * YMEP.LatticeCoercivity.variation (fun i : Fin n => u i) (fun i => u (i.val + 1)) := by
  have he := YMEP.LatticeContinuum.chain_error g 1 mesh h
    (fun i : Fin n => u i) (fun i => u (i.val + 1)) (by norm_num) hh hmax
  have hi := chain_residual_identity hg h u (fun i => (hh i).ne')
  change |(∑ i, YMEP.LatticeContinuum.cellContinuum g 1 (h i) (u i) (u (i.val + 1))) -
    YMEP.LatticeBogomolny.chainEnergy g h u| ≤ _ at he
  rw [hi] at he
  have hb := (abs_le.mp he).2
  change _ ≤ 1 * mesh * YMEP.LatticeCoercivity.variation
    (fun i : Fin n => u i) (fun i => u (i.val + 1)) / 2 at hb
  linarith

theorem chain_defect_coercive_bound {g mesh L B : ℝ} (hg : 0 < g) (hm : 0 ≤ mesh)
    {n : ℕ} (h : Fin n → ℝ) (u : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (hmax : ∀ i, h i ≤ mesh)
    (hL : YMEP.LatticeCoercivity.meshLength h ≤ L)
    (hB : YMEP.LatticeBogomolny.chainEnergy g h u ≤ B) :
    chainDefect g h u ≤ 2 * (YMEP.LatticeBogomolny.chainEnergy g h u -
      YMEP.LatticeBogomolny.endpointCost g (u 0) (u n)) + mesh * sqrt (2 * L * B / g) := by
  have he := chain_defect_energy_bound hg.le h u hh hmax
  have hv := YMEP.LatticeCoercivity.variation_energy_bound h
    (fun i : Fin n => u i) (fun i => u (i.val + 1)) hg (by norm_num) hh hL hB
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hm))

theorem scaled_root {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) :
    sqrt (g / h ^ 2) = sqrt g / h := by
  rw [sqrt_div hg, sqrt_sq_eq_abs, abs_of_pos hh]

/-- Apply the continuous residual estimate to one actual affine cell.
The parameter rescaling is proved with the local g and physical width h. -/
theorem cell_profile_bound {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (a b s : ℝ) :
    (b - YMEP.KinkVariational.profile g (s + h)) ^ 2 ≤
      exp (YMEP.KinkResidual.growth g * h) *
        ((a - YMEP.KinkVariational.profile g s) ^ 2 + cellDefect g h a b / sqrt g) := by
  let w := fun t => YMEP.KinkVariational.profile g (s + h * t)
  let p := fun t => h * YMEP.KinkVariational.slope g (s + h * t)
  have hw : ∀ t, HasDerivAt w (p t) t := by
    intro t
    have harg : HasDerivAt (fun x : ℝ => s + h * x) h t := by
      convert (hasDerivAt_const t s).fun_add ((hasDerivAt_id t).const_mul h) using 1 <;> first | rfl | ring
    convert (YMEP.KinkVariational.profile_hasDeriv hg (s + h * t)).comp t harg using 1 <;>
      first | rfl | (dsimp [p, w, Function.comp_def]; ring)
  have hpcont : Continuous p := by
    exact ((YMEP.KinkVariational.minimizer hg).slope_continuous.comp
      (continuous_const.add (continuous_id.const_mul h))).const_mul h
  have hp : ∀ t, sqrt (g / h ^ 2) * p t = YMEP.KinkResidual.force (w t) := by
    intro t
    rw [scaled_root hg.le hh]
    dsimp [p, w]
    have he : sqrt g / h * (h * YMEP.KinkVariational.slope g (s + h * t)) =
        sqrt g * YMEP.KinkVariational.slope g (s + h * t) := by field_simp
    rw [he, YMEP.KinkResidual.kink_first_order hg]
  have hb := YMEP.KinkResidual.finite_profile_bound (g := g / h ^ 2) (x := 1)
    (by positivity) (by norm_num) (YMEP.LatticeContinuum.affine a b) w (fun _ => b - a) p
    (affine_hasDeriv a b) hw continuous_const hpcont hp
  have hr : ∀ t, YMEP.KinkResidual.residual (g / h ^ 2)
      (YMEP.LatticeContinuum.affine a b t) (b - a) =
        YMEP.KinkResidual.residual g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h) := by
    intro t
    unfold YMEP.KinkResidual.residual
    rw [scaled_root hg.le hh]
    ring
  simp_rw [hr] at hb
  have hc : YMEP.KinkResidual.growth (g / h ^ 2) = YMEP.KinkResidual.growth g * h := by
    unfold YMEP.KinkResidual.growth
    rw [scaled_root hg.le hh]
    field_simp
  rw [hc, scaled_root hg.le hh] at hb
  have ha0 : YMEP.LatticeContinuum.affine a b 0 = a := by simp [YMEP.LatticeContinuum.affine]
  have ha1 : YMEP.LatticeContinuum.affine a b 1 = b := by simp [YMEP.LatticeContinuum.affine]
  rw [ha0, ha1] at hb
  dsimp only [w] at hb
  simp only [mul_one, add_zero, mul_zero] at hb
  have hquot : (∫ t in (0 : ℝ)..1,
      YMEP.KinkResidual.residual g (YMEP.LatticeContinuum.affine a b t) ((b - a) / h) ^ 2) /
        (sqrt g / h) = cellDefect g h a b / sqrt g := by
    unfold cellDefect
    field_simp
  rw [hquot] at hb
  exact hb

noncomputable def position (h : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, h i

@[simp] theorem position_zero (h : ℕ → ℝ) : position h 0 = 0 := by simp [position]

theorem position_succ (h : ℕ → ℝ) (n : ℕ) : position h (n + 1) = position h n + h n := by
  exact sum_range_succ h n

theorem position_nonneg (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) (n : ℕ) : 0 ≤ position h n := by
  exact sum_nonneg fun i _ => hh i

theorem chainDefect_succ (g : ℝ) (h u : ℕ → ℝ) (n : ℕ) :
    chainDefect g (fun i : Fin (n + 1) => h i) u =
      chainDefect g (fun i : Fin n => h i) u + cellDefect g (h n) (u n) (u (n + 1)) := by
  unfold chainDefect
  rw [Fin.sum_univ_eq_sum_range (fun i => cellDefect g (h i) (u i) (u (i + 1))),
    Fin.sum_univ_eq_sum_range (fun i => cellDefect g (h i) (u i) (u (i + 1))), sum_range_succ]

/-- Every original affine chain obeys this nodal profile bound. There is
no monotonicity or assumed shape of the lattice configuration. -/
theorem nodal_profile_bound {g : ℝ} (hg : 0 < g) (h u : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (n : ℕ) :
    (u n - YMEP.KinkVariational.profile g (position h n)) ^ 2 ≤
      exp (YMEP.KinkResidual.growth g * position h n) *
        ((u 0 - π) ^ 2 + chainDefect g (fun i : Fin n => h i) u / sqrt g) := by
  have hroot : 0 < sqrt g := sqrt_pos.mpr hg
  have hc : 0 ≤ YMEP.KinkResidual.growth g := by unfold YMEP.KinkResidual.growth; positivity
  induction n with
  | zero =>
      have hp : YMEP.KinkVariational.profile g 0 = π := by
        simp [YMEP.KinkVariational.profile, YMEP.FK.kink, arctan_one]
        ring
      simp [hp, chainDefect]
  | succ n ih =>
      have hb := cell_profile_bound hg (hh n) (u n) (u (n + 1)) (position h n)
      have hd0 := cellDefect_nonneg (hh n).le g (u n) (u (n + 1))
      have he1 : 1 ≤ exp (YMEP.KinkResidual.growth g * position h n) := by
        exact one_le_exp_iff.mpr (mul_nonneg hc (position_nonneg h (fun i => (hh i).le) n))
      have hd : cellDefect g (h n) (u n) (u (n + 1)) / sqrt g ≤
          exp (YMEP.KinkResidual.growth g * position h n) *
            (cellDefect g (h n) (u n) (u (n + 1)) / sqrt g) := by
        exact le_mul_of_one_le_left (div_nonneg hd0 hroot.le) he1
      have hsum := add_le_add ih hd
      have he := mul_le_mul_of_nonneg_left hsum
        (exp_pos (YMEP.KinkResidual.growth g * h n)).le
      rw [position_succ, chainDefect_succ]
      have hx : exp (YMEP.KinkResidual.growth g * (position h n + h n)) =
          exp (YMEP.KinkResidual.growth g * h n) *
            exp (YMEP.KinkResidual.growth g * position h n) := by
        rw [mul_add, exp_add]
        ring
      rw [hx]
      convert hb.trans he using 1; ring

theorem chainDefect_prefix_le {g : ℝ} (h u : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i)
    {n N : ℕ} (hn : n ≤ N) :
    chainDefect g (fun i : Fin n => h i) u ≤ chainDefect g (fun i : Fin N => h i) u := by
  unfold chainDefect
  rw [Fin.sum_univ_eq_sum_range (fun i => cellDefect g (h i) (u i) (u (i + 1))),
    Fin.sum_univ_eq_sum_range (fun i => cellDefect g (h i) (u i) (u (i + 1)))]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun i _ _ => cellDefect_nonneg (hh i) g (u i) (u (i + 1)))

/-- The original near-minimal chain has a small affine defect. Both the
energy bound and its distance above the calibration come from the explicit
competitor, rather than an energy-convergence premise. -/
theorem recovery_defect_bound {g h H L t : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hsmall : h < 2 * sqrt g) (hH : h ≤ H) (ht : 0 ≤ t) (n : ℕ) (u : ℕ → ℝ)
    (hL : YMEP.LatticeCoercivity.meshLength (fun _ : Fin n => h) ≤ L)
    (hleft : u 0 = YMEP.LatticeBogomolny.recurrenceProfile g h t 0)
    (hright : u n = YMEP.LatticeBogomolny.recurrenceProfile g h t n)
    (hcomp : YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h) u ≤
      YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h)
        (YMEP.LatticeBogomolny.recurrenceProfile g h t)) :
    chainDefect g (fun _ : Fin n => h) u ≤
      2 * YMEP.LatticeBogomolny.recoveryError g h + h *
        sqrt (2 * L * (8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H) / g) := by
  have hu := hcomp.trans (YMEP.LatticeBogomolny.explicit_recovery_upper hg hh hsmall ht n)
  rw [← hleft, ← hright] at hu
  have hB : YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h) u ≤
      8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H := by
    exact hu.trans (add_le_add (YMEP.LatticeBogomolny.endpoint_cost_upper hg.le _ _)
      (YMEP.LatticeBogomolny.recovery_error_mono hg.le hh.le hH))
  have hd := chain_defect_coercive_bound hg hh.le (fun _ : Fin n => h) u
    (fun _ => hh) (fun _ => le_rfl) hL hB
  linarith

/-- Under refinement, original near-minimal configurations converge to the
kink at any selected node in a fixed physical window. The chain need not
be monotone; the residual and energy bounds are derived from its competitor. -/
theorem compact_lattice_profile_convergence {g H R : ℝ} (hg : 0 < g)
    (n m : ℕ → ℕ) (h t L : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < 2 * sqrt g)
    (hH : ∀ j, h j ≤ H) (ht : ∀ j, 0 ≤ t j)
    (hL : ∀ j, YMEP.LatticeCoercivity.meshLength (fun _ : Fin (n j) => h j) ≤ L j)
    (hleft : ∀ j, u j 0 = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) 0)
    (hright : ∀ j, u j (n j) = YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j) (n j))
    (hcomp : ∀ j, YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j) (u j) ≤
      YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => h j)
        (YMEP.LatticeBogomolny.recurrenceProfile g (h j) (t j)))
    (hm : ∀ j, m j ≤ n j)
    (hR : ∀ j, position (fun _ => h j) (m j) ≤ R)
    (hcentre : Tendsto (fun j => u j 0) atTop (𝓝 π))
    (hmesh : Tendsto h atTop (𝓝 0))
    (hrefine : Tendsto (fun j => h j * sqrt
      (2 * L j * (8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H) / g)) atTop (𝓝 0)) :
    Tendsto (fun j => u j (m j) - YMEP.KinkVariational.profile g
      (position (fun _ => h j) (m j))) atTop (𝓝 0) := by
  let ε := fun j => 2 * YMEP.LatticeBogomolny.recoveryError g (h j) + h j * sqrt
    (2 * L j * (8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H) / g)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((YMEP.LatticeBogomolny.recovery_error_tendsto hmesh).const_mul 2).add hrefine
  have hεbound : ∀ j, chainDefect g (fun _ : Fin (n j) => h j) (u j) ≤ ε j := by
    intro j
    exact recovery_defect_bound hg (hh j) (hsmall j) (hH j) (ht j) (n j) (u j)
      (hL j) (hleft j) (hright j) (hcomp j)
  have hb : ∀ j, (u j (m j) - YMEP.KinkVariational.profile g
      (position (fun _ => h j) (m j))) ^ 2 ≤ exp (YMEP.KinkResidual.growth g * R) *
        ((u j 0 - π) ^ 2 + ε j / sqrt g) := by
    intro j
    have he := nodal_profile_bound hg (fun _ => h j) (u j) (fun _ => hh j) (m j)
    have hd := (chainDefect_prefix_le (fun _ => h j) (u j) (fun _ => (hh j).le) (hm j)).trans (hεbound j)
    have hD0 := chainDefect_nonneg g (fun _ : Fin (m j) => h j) (u j) (fun _ => (hh j).le)
    have heps0 : 0 ≤ ε j := hD0.trans hd
    have hfactor : 0 ≤ (u j 0 - π) ^ 2 + ε j / sqrt g := by positivity
    have hrate : 0 ≤ YMEP.KinkResidual.growth g := by unfold YMEP.KinkResidual.growth; positivity
    have hcoeff : (u j 0 - π) ^ 2 + chainDefect g (fun _ : Fin (m j) => h j) (u j) / sqrt g ≤
        (u j 0 - π) ^ 2 + ε j / sqrt g :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hd (sqrt_nonneg g))
    exact he.trans ((mul_le_mul_of_nonneg_left hcoeff (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hR j) hrate)) hfactor))
  have hlim : Tendsto (fun j => exp (YMEP.KinkResidual.growth g * R) *
      ((u j 0 - π) ^ 2 + ε j / sqrt g)) atTop (𝓝 0) := by
    simpa using (((hcentre.sub (tendsto_const_nhds (x := π))).pow 2).add
      (hε.div_const (sqrt g))).const_mul (exp (YMEP.KinkResidual.growth g * R))
  have hs := Real.continuous_sqrt.tendsto 0 |>.comp hlim
  simp only [sqrt_zero] at hs
  apply squeeze_zero_norm (fun j => ?_) hs
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hb j)

theorem kink_profile_lipschitz {g : ℝ} (hg : 0 < g) (a b : ℝ) :
    |YMEP.KinkVariational.profile g b - YMEP.KinkVariational.profile g a| ≤
      2 / sqrt g * |b - a| := by
  have hroot := sqrt_pos.mpr hg
  have hder : ∀ x, ‖YMEP.KinkVariational.slope g x‖ ≤ 2 / sqrt g := by
    intro x
    rw [Real.norm_eq_abs]
    apply (le_div_iff₀ hroot).mpr
    have he := congrArg abs (YMEP.KinkResidual.kink_first_order hg x)
    rw [abs_mul, abs_of_pos hroot] at he
    have hforce : |YMEP.KinkResidual.force (YMEP.KinkVariational.profile g x)| ≤ 2 := by
      unfold YMEP.KinkResidual.force
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sin_le_one (YMEP.KinkVariational.profile g x / 2)]
    nlinarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x (_ : x ∈ (Set.univ : Set ℝ)) => (YMEP.KinkVariational.profile_hasDeriv hg x).hasDerivWithinAt)
      (fun x _ => hder x) convex_univ (Set.mem_univ a) (Set.mem_univ b)

/-- Refining affine interpolation inherits the nodal profile convergence. -/
theorem affine_profile_bound {g h t : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b s : ℝ) :
    |YMEP.LatticeContinuum.affine a b t - YMEP.KinkVariational.profile g (s + h * t)| ≤
      |a - YMEP.KinkVariational.profile g s| +
      |b - YMEP.KinkVariational.profile g (s + h)| + 2 / sqrt g * h := by
  let k := YMEP.KinkVariational.profile g
  let chord := (1 - t) * k s + t * k (s + h)
  have hA : |YMEP.LatticeContinuum.affine a b t - chord| ≤ |a - k s| + |b - k (s + h)| := by
    have he : YMEP.LatticeContinuum.affine a b t - chord =
        (1 - t) * (a - k s) + t * (b - k (s + h)) := by dsimp [YMEP.LatticeContinuum.affine, chord]; ring
    rw [he]
    calc |(1 - t) * (a - k s) + t * (b - k (s + h))| ≤
        |(1 - t) * (a - k s)| + |t * (b - k (s + h))| := abs_add_le _ _
         _ = (1 - t) * |a - k s| + t * |b - k (s + h)| := by
           rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht0]
         _ ≤ _ := by
           apply add_le_add
           · exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
           · exact mul_le_of_le_one_left (abs_nonneg _) ht1
  have hstart : |k s - k (s + h * t)| ≤ 2 / sqrt g * h := by
    have he := kink_profile_lipschitz hg (s + h * t) s
    dsimp [k]
    refine he.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha : |s - (s + h * t)| = h * t := by
      rw [show s - (s + h * t) = -(h * t) by ring, abs_neg, abs_of_nonneg (mul_nonneg hh ht0)]
    rw [ha]
    exact mul_le_of_le_one_right hh ht1
  have hend : |k (s + h) - k (s + h * t)| ≤ 2 / sqrt g * h := by
    have he := kink_profile_lipschitz hg (s + h * t) (s + h)
    refine he.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha : |s + h - (s + h * t)| = h * (1 - t) := by
      rw [show s + h - (s + h * t) = h * (1 - t) by ring,
        abs_of_nonneg (mul_nonneg hh (by linarith : 0 ≤ 1 - t))]
    rw [ha]
    exact mul_le_of_le_one_right hh (by linarith)
  have hK : |chord - k (s + h * t)| ≤ 2 / sqrt g * h := by
    have he : chord - k (s + h * t) = (1 - t) * (k s - k (s + h * t)) +
        t * (k (s + h) - k (s + h * t)) := by dsimp [chord]; ring
    rw [he]
    calc _ ≤ |(1 - t) * (k s - k (s + h * t))| +
          |t * (k (s + h) - k (s + h * t))| := abs_add_le _ _
         _ = (1 - t) * |k s - k (s + h * t)| + t * |k (s + h) - k (s + h * t)| := by
           rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht0]
         _ ≤ (1 - t) * (2 / sqrt g * h) + t * (2 / sqrt g * h) := by gcongr
         _ = _ := by ring
  have he : YMEP.LatticeContinuum.affine a b t - k (s + h * t) =
      (YMEP.LatticeContinuum.affine a b t - chord) + (chord - k (s + h * t)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hA hK)

theorem affine_profile_convergence {g : ℝ} (hg : 0 < g)
    (h t a b s : ℕ → ℝ) (hh : ∀ j, 0 ≤ h j)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hmesh : Tendsto h atTop (𝓝 0))
    (ha : Tendsto (fun j => a j - YMEP.KinkVariational.profile g (s j)) atTop (𝓝 0))
    (hb : Tendsto (fun j => b j - YMEP.KinkVariational.profile g (s j + h j)) atTop (𝓝 0)) :
    Tendsto (fun j => YMEP.LatticeContinuum.affine (a j) (b j) (t j) -
      YMEP.KinkVariational.profile g (s j + h j * t j)) atTop (𝓝 0) := by
  have he := (ha.abs.add hb.abs).add (hmesh.const_mul (2 / sqrt g))
  simp only [abs_zero, add_zero, mul_zero] at he
  apply squeeze_zero_norm (fun j => ?_) he
  rw [Real.norm_eq_abs]
  exact affine_profile_bound hg (hh j) (ht j).1 (ht j).2 _ _ _

end YMEP.LatticeResidual
