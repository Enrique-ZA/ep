import YMEP.LatticeCoercivity

/-!
# A discrete topological comparison for the original nonlinear lattice

RSSET source: J. M. Speight and R. S. Ward, Kink dynamics in a novel discrete
sine-Gordon system, Nonlinearity 7 (1994), 475–484,
https://arxiv.org/html/patt-sol/9911008 , equations (4)–(12).
Cargo: the trigonometric telescoping factorization and square completion.
The source's modified action is only an auxiliary comparison. The action
bounded here is the existing quadratic-elastic, left-node cosine action;
its discrepancy is proved explicitly and is not set to zero.
-/

namespace YMEP.LatticeBogomolny

open Real Finset Filter
open scoped Topology

noncomputable def endpointCost (g a b : ℝ) : ℝ :=
  4 * sqrt g * (cos (a / 2) - cos (b / 2))

noncomputable def linkD (h a b : ℝ) : ℝ := 4 / h * sin ((b - a) / 4)
noncomputable def linkF (a b : ℝ) : ℝ := 2 * sin ((a + b) / 4)
noncomputable def auxiliaryCell (g h a b : ℝ) : ℝ :=
  8 * g / h * sin ((b - a) / 4) ^ 2 +
    h * YMEP.LatticeContinuum.potential ((a + b) / 2)

/-- The exact endpoint factorization carries the source's orientation. -/
theorem endpoint_factorization (a b : ℝ) :
    cos (a / 2) - cos (b / 2) =
      2 * sin ((b - a) / 4) * sin ((a + b) / 4) := by
  have ha : a / 2 = (a + b) / 4 - (b - a) / 4 := by ring
  have hb : b / 2 = (a + b) / 4 + (b - a) / 4 := by ring
  rw [ha, hb, cos_sub, cos_add]
  ring

theorem midpoint_potential (a b : ℝ) :
    YMEP.LatticeContinuum.potential ((a + b) / 2) =
      2 * sin ((a + b) / 4) ^ 2 := by
  unfold YMEP.LatticeContinuum.potential
  have he : (a + b) / 2 = 2 * ((a + b) / 4) := by ring
  rw [he, cos_two_mul]
  nlinarith [sin_sq_add_cos_sq ((a + b) / 4)]

theorem auxiliary_completion {g h : ℝ} (hg : 0 ≤ g) (hh : h ≠ 0) (a b : ℝ) :
    auxiliaryCell g h a b = endpointCost g a b +
      h / 2 * (sqrt g * linkD h a b - linkF a b) ^ 2 := by
  unfold auxiliaryCell endpointCost linkD linkF
  rw [midpoint_potential, endpoint_factorization]
  have hs := sq_sqrt hg
  field_simp
  nlinarith [hs]

theorem auxiliary_lower_bound {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (a b : ℝ) :
    endpointCost g a b ≤ auxiliaryCell g h a b := by
  rw [auxiliary_completion hg hh.ne']
  exact le_add_of_nonneg_right (by positivity)

theorem auxiliary_attained {g h : ℝ} (hg : 0 ≤ g) (hh : h ≠ 0) (a b : ℝ)
    (hbps : sqrt g * linkD h a b = linkF a b) :
    auxiliaryCell g h a b = endpointCost g a b := by
  rw [auxiliary_completion hg hh, hbps]
  simp

/-- The modified elastic term is no larger than the original quadratic one. -/
theorem auxiliary_elastic_le {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (a b : ℝ) :
    8 * g / h * sin ((b - a) / 4) ^ 2 ≤ g / (2 * h) * (b - a) ^ 2 := by
  have hs := mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := (b - a) / 4))
    (show 0 ≤ 8 * g / h by positivity)
  convert hs using 1; ring

theorem midpoint_potential_error (a b : ℝ) :
    |YMEP.LatticeContinuum.potential ((a + b) / 2) -
      YMEP.LatticeContinuum.potential a| ≤ |b - a| / 2 := by
  have hp := YMEP.LatticeContinuum.potential_lipschitz ((a + b) / 2) a
  have he : (a + b) / 2 - a = (b - a) / 2 := by ring
  simpa only [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hp

/-- A finite-mesh topological bound for the unchanged original cell. -/
theorem original_cell_lower {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (a b : ℝ) :
    endpointCost g a b - h * |b - a| / 2 ≤
      YMEP.LatticeContinuum.cellDiscrete g 1 h a b := by
  have he := auxiliary_elastic_le hg hh a b
  have hp := (abs_le.mp (midpoint_potential_error a b)).2
  have hp' := mul_le_mul_of_nonneg_left hp hh.le
  have ha := auxiliary_lower_bound hg hh a b
  unfold auxiliaryCell YMEP.LatticeContinuum.cellDiscrete at *
  nlinarith

/-- The endpoints telescope on a connected chain; no endpoint-sum premise. -/
theorem endpoint_sum (g : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    (∑ i : Fin n, endpointCost g (u i) (u (i.val + 1))) =
      endpointCost g (u 0) (u n) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => endpointCost g (u i) (u (i + 1)))]
  induction n with
  | zero => simp [endpointCost]
  | succ n ih =>
      rw [sum_range_succ, ih]
      unfold endpointCost
      ring

noncomputable def chainEnergy (g : ℝ) {n : ℕ} (h : Fin n → ℝ) (u : ℕ → ℝ) : ℝ :=
  YMEP.LatticeCoercivity.discreteEnergy g 1 h (fun i => u i) (fun i => u (i.val + 1))

/-- The only error in the lower bound is the explicit substrate sampling term. -/
theorem original_chain_lower {g mesh : ℝ} (hg : 0 ≤ g) (_hm : 0 ≤ mesh)
    {n : ℕ} (h : Fin n → ℝ) (u : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (hmax : ∀ i, h i ≤ mesh) :
    endpointCost g (u 0) (u n) - mesh / 2 *
      YMEP.LatticeCoercivity.variation (fun i : Fin n => u i) (fun i => u (i.val + 1)) ≤
      chainEnergy g h u := by
  have hc := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
    original_cell_lower hg (hh i) (u i) (u (i.val + 1))
  have hm' : (∑ i : Fin n, h i * |u (i.val + 1) - u i| / 2) ≤
      mesh / 2 * YMEP.LatticeCoercivity.variation (fun i : Fin n => u i)
        (fun i => u (i.val + 1)) := by
    unfold YMEP.LatticeCoercivity.variation
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have he := mul_le_mul_of_nonneg_right (hmax i) (abs_nonneg (u (i.val + 1) - u i))
    nlinarith
  rw [sum_sub_distrib, endpoint_sum] at hc
  exact (sub_le_sub_left hm' _).trans hc

/-- Bounded original energy supplies all variation control in the lower bound. -/
theorem original_chain_lower_from_energy {g mesh L B : ℝ} (hg : 0 < g) (hm : 0 ≤ mesh)
    {n : ℕ} (h : Fin n → ℝ) (u : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (hmax : ∀ i, h i ≤ mesh)
    (hL : YMEP.LatticeCoercivity.meshLength h ≤ L) (hB : chainEnergy g h u ≤ B) :
    endpointCost g (u 0) (u n) - mesh / 2 * sqrt (2 * L * B / g) ≤
      chainEnergy g h u := by
  have hv := YMEP.LatticeCoercivity.variation_energy_bound h
    (fun i : Fin n => u i) (fun i => u (i.val + 1)) hg (by norm_num) hh hL hB
  have he := mul_le_mul_of_nonneg_left hv (show 0 ≤ mesh / 2 by positivity)
  exact (sub_le_sub_left he _).trans (original_chain_lower hg.le hm h u hh hmax)

theorem unit_endpoints (g : ℝ) : endpointCost g 0 (2 * π) = 8 * sqrt g := by
  simp [endpointCost]
  ring

/-- Taylor's global sine remainder gives an explicit elastic discrepancy. -/
theorem elastic_trig_remainder (x : ℝ) :
    x ^ 2 - sin x ^ 2 ≤ x ^ 4 / 3 := by
  calc
    x ^ 2 - sin x ^ 2 = (x - sin x) * (x + sin x) := by ring
    _ ≤ |x - sin x| * |x + sin x| := by
      rw [← abs_mul]
      exact le_abs_self _
    _ ≤ (|x| ^ 3 / 6) * (2 * |x|) := by
      apply mul_le_mul (abs_sub_sin_le x)
        ((abs_add_le x (sin x)).trans (by linarith [abs_sin_le_abs (x := x)]))
        (abs_nonneg _) (by positivity)
    _ = x ^ 4 / 3 := by
      have hs : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
             _ = (x ^ 2) ^ 2 := by rw [sq_abs]
             _ = x ^ 4 := by ring
      nlinarith [hs]

/-- A two-sided comparison, including the unchanged quadratic elastic term. -/
theorem original_cell_upper {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (a b : ℝ) :
    YMEP.LatticeContinuum.cellDiscrete g 1 h a b ≤
      auxiliaryCell g h a b + g * (b - a) ^ 4 / (96 * h) + h * |b - a| / 2 := by
  have he := mul_le_mul_of_nonneg_left (elastic_trig_remainder ((b - a) / 4))
    (show 0 ≤ 8 * g / h by positivity)
  have he' : g / (2 * h) * (b - a) ^ 2 -
      8 * g / h * sin ((b - a) / 4) ^ 2 ≤ g * (b - a) ^ 4 / (96 * h) := by
    convert he using 1 <;> ring
  have hp := (abs_le.mp (midpoint_potential_error a b)).1
  have hp' := mul_le_mul_of_nonneg_left hp hh.le
  unfold auxiliaryCell YMEP.LatticeContinuum.cellDiscrete
  nlinarith

/-- The source recurrence implies the square vanishes, with local stiffness. -/
theorem arctan_link_bps {g h : ℝ} (hh : h ≠ 0) (x y : ℝ)
    (hrec : (2 * sqrt g - h) * y = (2 * sqrt g + h) * x) :
    sqrt g * linkD h (4 * arctan x) (4 * arctan y) =
      linkF (4 * arctan x) (4 * arctan y) := by
  unfold linkD linkF
  rw [show (4 * arctan y - 4 * arctan x) / 4 = arctan y - arctan x by ring,
    show (4 * arctan x + 4 * arctan y) / 4 = arctan x + arctan y by ring,
    sin_sub, sin_add, sin_arctan, sin_arctan, cos_arctan, cos_arctan]
  have hx : sqrt (1 + x ^ 2) ≠ 0 := by positivity
  have hy : sqrt (1 + y ^ 2) ≠ 0 := by positivity
  field_simp
  nlinarith [hrec]

noncomputable def recurrenceRatio (g h : ℝ) : ℝ :=
  (2 * sqrt g + h) / (2 * sqrt g - h)

theorem recurrence_ratio_bps {g h : ℝ} (hh : h ≠ 0)
    (hden : 2 * sqrt g - h ≠ 0) (x : ℝ) :
    sqrt g * linkD h (4 * arctan x) (4 * arctan (recurrenceRatio g h * x)) =
      linkF (4 * arctan x) (4 * arctan (recurrenceRatio g h * x)) := by
  apply arctan_link_bps hh
  unfold recurrenceRatio
  field_simp

/-- No assumed small increment: the exact BPS equation and Jordan's
inequality force a mesh-proportional increment in the monotone wall sector. -/
theorem bps_increment_bound {g h a b : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hab : a ≤ b) (hspan : b - a ≤ 2 * π)
    (hbps : sqrt g * linkD h a b = linkF a b) :
    |b - a| ≤ π / sqrt g * h := by
  have hs := mul_le_sin (show 0 ≤ (b - a) / 4 by linarith)
    (show (b - a) / 4 ≤ π / 2 by linarith)
  have hF : linkF a b ≤ 2 := by
    unfold linkF
    linarith [sin_le_one ((a + b) / 4)]
  have hsg := sqrt_pos.mpr hg
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * sqrt g / h by positivity)
  have hb : 4 * sqrt g / h * sin ((b - a) / 4) ≤ 2 := by
    have he : 4 * sqrt g / h * sin ((b - a) / 4) = sqrt g * linkD h a b := by
      unfold linkD
      ring
    rw [he, hbps]
    exact hF
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have he : 4 * sqrt g / h * (2 / π * ((b - a) / 4)) =
      2 * sqrt g * (b - a) / (π * h) := by ring
  rw [he] at hmul
  have hb' : 2 * sqrt g * (b - a) ≤ 2 * (π * h) :=
    (div_le_iff₀ (by positivity : 0 < π * h)).mp (hmul.trans hb)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hsg).mpr
  exact (show (b - a) * sqrt g ≤ π * h by nlinarith)

theorem quartic_mesh_bound {d C h mesh : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hmax : h ≤ mesh) (hd : |d| ≤ C * h) :
    d ^ 4 / h ≤ C ^ 3 * mesh ^ 2 * |d| := by
  have he : d ^ 4 = |d| ^ 3 * |d| := by
    calc d ^ 4 = (d ^ 2) ^ 2 := by ring
         _ = (|d| ^ 2) ^ 2 := by rw [sq_abs]
         _ = |d| ^ 3 * |d| := by ring
  calc d ^ 4 / h = |d| ^ 3 / h * |d| := by rw [he]; ring
       _ ≤ (C * h) ^ 3 / h * |d| := by gcongr
       _ = C ^ 3 * h ^ 2 * |d| := by field_simp
       _ ≤ C ^ 3 * mesh ^ 2 * |d| := by gcongr

theorem chain_variation_of_monotone (n : ℕ) (u : ℕ → ℝ) (hu : Monotone u) :
    YMEP.LatticeCoercivity.variation (fun i : Fin n => u i)
      (fun i => u (i.val + 1)) = u n - u 0 := by
  unfold YMEP.LatticeCoercivity.variation
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_add_right _ _)))]
  rw [Fin.sum_univ_eq_sum_range (fun i => u (i + 1) - u i)]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

noncomputable def recoveryError (g mesh : ℝ) : ℝ :=
  2 * π * (mesh / 2 + g * (π / sqrt g) ^ 3 * mesh ^ 2 / 96)

/-- A monotone exact auxiliary kink is a recovery competitor for the original
action, with a proved error and no assumption about its original energy. -/
theorem original_chain_upper_bps {g mesh : ℝ} (hg : 0 < g) (hm : 0 ≤ mesh)
    {n : ℕ} (h : Fin n → ℝ) (u : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (hmax : ∀ i, h i ≤ mesh)
    (hu : Monotone u) (hspan : u n - u 0 ≤ 2 * π)
    (hbps : ∀ i : Fin n, sqrt g * linkD (h i) (u i) (u (i.val + 1)) =
      linkF (u i) (u (i.val + 1))) :
    chainEnergy g h u ≤ endpointCost g (u 0) (u n) + recoveryError g mesh := by
  have hlocal : ∀ i : Fin n,
      YMEP.LatticeContinuum.cellDiscrete g 1 (h i) (u i) (u (i.val + 1)) ≤
        endpointCost g (u i) (u (i.val + 1)) +
          (mesh / 2 + g * (π / sqrt g) ^ 3 * mesh ^ 2 / 96) * |u (i.val + 1) - u i| := by
    intro i
    have hab : u i ≤ u (i.val + 1) := hu (by omega)
    have hs : u (i.val + 1) - u i ≤ 2 * π := by
      have hleft : u 0 ≤ u i := hu (by omega)
      have hright : u (i.val + 1) ≤ u n := hu (by omega)
      linarith
    have hinc := bps_increment_bound hg (hh i) hab hs (hbps i)
    have hquart := quartic_mesh_bound (by positivity : 0 ≤ π / sqrt g)
      (hh i) (hmax i) hinc
    have hquart' := mul_le_mul_of_nonneg_left hquart (show 0 ≤ g / 96 by positivity)
    have hquart'' : g * (u (i.val + 1) - u i) ^ 4 / (96 * h i) ≤
        g * (π / sqrt g) ^ 3 * mesh ^ 2 / 96 * |u (i.val + 1) - u i| := by
      convert hquart' using 1 <;> ring
    have hpot := mul_le_mul_of_nonneg_right (hmax i) (abs_nonneg (u (i.val + 1) - u i))
    have he := original_cell_upper hg.le (hh i) (u i) (u (i.val + 1))
    rw [auxiliary_attained hg.le (hh i).ne' _ _ (hbps i)] at he
    linarith
  have hc := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hlocal i
  rw [sum_add_distrib, endpoint_sum, ← mul_sum] at hc
  have hv := chain_variation_of_monotone n u hu
  change (∑ i : Fin n, |u (i.val + 1) - u i|) = _ at hv
  rw [hv] at hc
  have hcoef : 0 ≤ mesh / 2 + g * (π / sqrt g) ^ 3 * mesh ^ 2 / 96 := by positivity
  have he := mul_le_mul_of_nonneg_left hspan hcoef
  unfold chainEnergy YMEP.LatticeCoercivity.discreteEnergy
  unfold recoveryError
  nlinarith

theorem endpoint_cost_upper {g : ℝ} (_hg : 0 ≤ g) (a b : ℝ) :
    endpointCost g a b ≤ 8 * sqrt g := by
  have hp : cos (a / 2) - cos (b / 2) ≤ 2 := by
    linarith [cos_le_one (a / 2), neg_one_le_cos (b / 2)]
  unfold endpointCost
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * sqrt g by positivity)]

noncomputable def recurrenceProfile (g h t : ℝ) (i : ℕ) : ℝ :=
  4 * arctan (t * recurrenceRatio g h ^ i)

/-- The finite-chain competitor is explicit; the BPS link is not a premise. -/
theorem recurrence_profile_bps {g h : ℝ} (hh : h ≠ 0)
    (hden : 2 * sqrt g - h ≠ 0) (t : ℝ) (i : ℕ) :
    sqrt g * linkD h (recurrenceProfile g h t i) (recurrenceProfile g h t (i + 1)) =
      linkF (recurrenceProfile g h t i) (recurrenceProfile g h t (i + 1)) := by
  have he : t * recurrenceRatio g h ^ (i + 1) =
      recurrenceRatio g h * (t * recurrenceRatio g h ^ i) := by rw [pow_succ]; ring
  unfold recurrenceProfile
  rw [he]
  exact recurrence_ratio_bps hh hden _

theorem recurrence_ratio_gt_one {g h : ℝ} (hh : 0 < h) (hsmall : h < 2 * sqrt g) :
    1 < recurrenceRatio g h := by
  unfold recurrenceRatio
  apply (one_lt_div (by linarith : 0 < 2 * sqrt g - h)).mpr
  linarith

theorem recurrence_profile_monotone {g h : ℝ} (hh : 0 < h)
    (hsmall : h < 2 * sqrt g) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (recurrenceProfile g h t) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold recurrenceProfile
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  apply arctan_le_arctan_iff.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  have hr := recurrence_ratio_gt_one hh hsmall
  rw [pow_succ]
  nlinarith [pow_nonneg (by linarith : 0 ≤ recurrenceRatio g h) i]

theorem recurrence_profile_span {g h : ℝ} (hh : 0 < h)
    (hsmall : h < 2 * sqrt g) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    recurrenceProfile g h t n - recurrenceProfile g h t 0 ≤ 2 * π := by
  have hr := recurrence_ratio_gt_one hh hsmall
  have ht' : 0 ≤ t * recurrenceRatio g h ^ n := by positivity
  have ha := arctan_lt_pi_div_two (t * recurrenceRatio g h ^ n)
  have hb : 0 ≤ arctan t := by simpa using arctan_le_arctan_iff.mpr ht
  simp only [recurrenceProfile, pow_zero, mul_one]
  linarith

theorem explicit_recovery_upper {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hsmall : h < 2 * sqrt g) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    chainEnergy g (fun _ : Fin n => h) (recurrenceProfile g h t) ≤
      endpointCost g (recurrenceProfile g h t 0) (recurrenceProfile g h t n) +
        recoveryError g h := by
  apply original_chain_upper_bps hg hh.le _ _ (fun _ => hh) (fun _ => le_rfl)
    (recurrence_profile_monotone hh hsmall ht) (recurrence_profile_span hh hsmall ht n)
  intro i
  exact recurrence_profile_bps hh.ne' (by linarith) t i

theorem recovery_error_tendsto {g : ℝ} {mesh : ℕ → ℝ}
    (hm : Tendsto mesh atTop (𝓝 0)) :
    Tendsto (fun j => recoveryError g (mesh j)) atTop (𝓝 0) := by
  have he : (fun j => recoveryError g (mesh j)) =
      (fun j => 2 * π * (mesh j / 2 + (g * (π / sqrt g) ^ 3 / 96) * mesh j ^ 2)) := by
    funext j
    unfold recoveryError
    ring
  rw [he]
  simpa using ((hm.div_const 2).add
    ((hm.pow 2).const_mul (g * (π / sqrt g) ^ 3 / 96))).const_mul (2 * π)

theorem recovery_error_mono {g h H : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hH : h ≤ H) :
    recoveryError g h ≤ recoveryError g H := by
  unfold recoveryError
  gcongr

/-- The topological cost limit follows from the explicit profile endpoints. -/
theorem recurrence_endpoint_limit {g : ℝ} (n : ℕ → ℕ) (mesh t : ℕ → ℝ)
    (ht0 : Tendsto t atTop (𝓝 0))
    (htop : Tendsto (fun j => t j * recurrenceRatio g (mesh j) ^ n j) atTop atTop) :
    Tendsto (fun j => endpointCost g (recurrenceProfile g (mesh j) (t j) 0)
      (recurrenceProfile g (mesh j) (t j) (n j))) atTop (𝓝 (8 * sqrt g)) := by
  have hleft : Tendsto (fun j => recurrenceProfile g (mesh j) (t j) 0) atTop (𝓝 0) := by
    simpa only [recurrenceProfile, pow_zero, mul_one, arctan_zero, mul_zero, Function.comp_apply] using
      ((continuous_arctan.tendsto 0).comp ht0).const_mul 4
  have hright : Tendsto (fun j => recurrenceProfile g (mesh j) (t j) (n j))
      atTop (𝓝 (2 * π)) := by
    simpa only [recurrenceProfile, Function.comp_apply,
      show (4 : ℝ) * (π / 2) = 2 * π by ring] using
        ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp htop).const_mul 4
  have hc0 := (continuous_cos.tendsto 0).comp (by simpa using hleft.div_const 2)
  have hcπ := (continuous_cos.tendsto π).comp (by simpa using hright.div_const 2)
  have he : 4 * sqrt g * (cos 0 - cos π) = 8 * sqrt g := by simp; ring
  simpa only [endpointCost, he, Function.comp_apply] using (hc0.sub hcπ).const_mul (4 * sqrt g)

/-- Near-minimal original chains converge in energy to the continuum wall
minimum. The original energy bound is derived from an explicit competitor.
The two remaining refinement conditions concern endpoints and mesh/length,
not convergence of any energy or any assumption of the desired minimum. -/
theorem minimizing_energy_convergence {g H : ℝ} (hg : 0 < g)
    (n : ℕ → ℕ) (mesh t L : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < mesh j) (hsmall : ∀ j, mesh j < 2 * sqrt g)
    (hH : ∀ j, mesh j ≤ H) (ht : ∀ j, 0 ≤ t j)
    (hL : ∀ j, YMEP.LatticeCoercivity.meshLength (fun _ : Fin (n j) => mesh j) ≤ L j)
    (hleft : ∀ j, u j 0 = recurrenceProfile g (mesh j) (t j) 0)
    (hright : ∀ j, u j (n j) = recurrenceProfile g (mesh j) (t j) (n j))
    (hcomp : ∀ j, chainEnergy g (fun _ : Fin (n j) => mesh j) (u j) ≤
      chainEnergy g (fun _ : Fin (n j) => mesh j) (recurrenceProfile g (mesh j) (t j)))
    (ht0 : Tendsto t atTop (𝓝 0))
    (htop : Tendsto (fun j => t j * recurrenceRatio g (mesh j) ^ n j) atTop atTop)
    (hmesh : Tendsto mesh atTop (𝓝 0))
    (herr : Tendsto (fun j => mesh j / 2 *
      sqrt (2 * L j * (8 * sqrt g + recoveryError g H) / g)) atTop (𝓝 0)) :
    Tendsto (fun j => chainEnergy g (fun _ : Fin (n j) => mesh j) (u j))
      atTop (𝓝 (8 * sqrt g)) := by
  let v := fun j => recurrenceProfile g (mesh j) (t j)
  let B := 8 * sqrt g + recoveryError g H
  have hend := recurrence_endpoint_limit n mesh t ht0 htop
  have hupper : ∀ j, chainEnergy g (fun _ : Fin (n j) => mesh j) (u j) ≤
      endpointCost g (v j 0) (v j (n j)) + recoveryError g (mesh j) := by
    intro j
    exact (hcomp j).trans (explicit_recovery_upper hg (hh j) (hsmall j) (ht j) (n j))
  have hB : ∀ j, chainEnergy g (fun _ : Fin (n j) => mesh j) (u j) ≤ B := by
    intro j
    exact (hupper j).trans (add_le_add (endpoint_cost_upper hg.le _ _)
      (recovery_error_mono hg.le (hh j).le (hH j)))
  have hlower : ∀ j,
      endpointCost g (v j 0) (v j (n j)) - mesh j / 2 * sqrt (2 * L j * B / g) ≤
        chainEnergy g (fun _ : Fin (n j) => mesh j) (u j) := by
    intro j
    have he := original_chain_lower_from_energy hg (hh j).le
      (fun _ : Fin (n j) => mesh j) (u j) (fun _ => hh j) (fun _ => le_rfl) (hL j) (hB j)
    rw [hleft j, hright j] at he
    exact he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun j => endpointCost g (v j 0) (v j (n j)) -
      mesh j / 2 * sqrt (2 * L j * B / g)) atTop (𝓝 (8 * sqrt g)) from
      by simpa only [sub_zero] using hend.sub herr)
    (show Tendsto (fun j => endpointCost g (v j 0) (v j (n j)) + recoveryError g (mesh j))
      atTop (𝓝 (8 * sqrt g)) from
      by simpa only [add_zero] using hend.add (recovery_error_tendsto hmesh))
    hlower hupper

/-- Every converging bounded-energy family has the topological lower limit.
Domain lengths may grow if the displayed mesh/coercivity error tends to zero. -/
theorem energy_limit_lower {g B E : ℝ} (hg : 0 < g)
    (n : ℕ → ℕ) (h : (j : ℕ) → Fin (n j) → ℝ) (u : ℕ → ℕ → ℝ)
    (mesh L : ℕ → ℝ)
    (hh : ∀ j i, 0 < h j i) (hm : ∀ j, 0 ≤ mesh j)
    (hmax : ∀ j i, h j i ≤ mesh j)
    (hL : ∀ j, YMEP.LatticeCoercivity.meshLength (h j) ≤ L j)
    (hB : ∀ j, chainEnergy g (h j) (u j) ≤ B)
    (hend : Tendsto (fun j => endpointCost g (u j 0) (u j (n j))) atTop (𝓝 (8 * sqrt g)))
    (herr : Tendsto (fun j => mesh j / 2 * sqrt (2 * L j * B / g)) atTop (𝓝 0))
    (hE : Tendsto (fun j => chainEnergy g (h j) (u j)) atTop (𝓝 E)) :
    8 * sqrt g ≤ E := by
  have ht := hend.sub herr
  simp only [sub_zero] at ht
  exact le_of_tendsto_of_tendsto' ht hE fun j =>
    original_chain_lower_from_energy hg (hm j) (h j) (u j) (hh j) (hmax j) (hL j) (hB j)

end YMEP.LatticeBogomolny
