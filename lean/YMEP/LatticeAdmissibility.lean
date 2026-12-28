import YMEP.LatticeResidual
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Attainment and energy-selected centres of the original finite chain

RSSET: T. Schmidt, Calculus of Variations (2020), §2.1,
https://www.math.uni-hamburg.de/home/comi/CalcVar_Schmidt.pdf ;
Garibaldi–Petite–Thieullen, doi:10.1007/s00023-017-0589-7, introduction.
Only compact-sublevel minimization travels. The actual quadratic elastic
and full cosine substrate are retained for arbitrary endpoint values.
No monotonicity, phase-box restriction, or modified lattice is assumed.
-/

namespace YMEP.LatticeAdmissibility

open Real Finset Set Filter
open scoped Topology

noncomputable def energy {n : ℕ} (g K : ℝ) (h : Fin n → ℝ)
    (u : Fin (n + 1) → ℝ) : ℝ :=
  YMEP.LatticeCoercivity.discreteEnergy g K h (fun i => u i.castSucc) (fun i => u i.succ)

noncomputable def variation {n : ℕ} (u : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, |u i.succ - u i.castSucc|

noncomputable def boundary {n : ℕ} (a b : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {u | u 0 = a ∧ u (Fin.last n) = b}

noncomputable def sublevel {n : ℕ} (g K : ℝ) (h : Fin n → ℝ) (a b B : ℝ) :=
  boundary (n := n) a b ∩ {u | energy g K h u ≤ B}

theorem energy_continuous {n : ℕ} (g K : ℝ) (h : Fin n → ℝ) :
    Continuous (energy g K h) := by
  unfold energy YMEP.LatticeCoercivity.discreteEnergy YMEP.LatticeContinuum.cellDiscrete
    YMEP.LatticeContinuum.potential
  fun_prop

theorem boundary_closed (n : ℕ) (a b : ℝ) : IsClosed (boundary (n := n) a b) := by
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply (Fin.last n)) continuous_const)

theorem sublevel_closed {n : ℕ} (g K : ℝ) (h : Fin n → ℝ) (a b B : ℝ) :
    IsClosed (sublevel g K h a b B) :=
  (boundary_closed n a b).inter (isClosed_le (energy_continuous g K h) continuous_const)

theorem energy_nonneg {n : ℕ} {g K : ℝ} (hg : 0 ≤ g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (u : Fin (n + 1) → ℝ) :
    0 ≤ energy g K h u :=
  YMEP.LatticeCoercivity.energy_nonneg h _ _ hg hK hh

theorem variation_nonneg {n : ℕ} (u : Fin (n + 1) → ℝ) : 0 ≤ variation u :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem displacement_bound {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    |u i - u 0| ≤ (i.val : ℝ) * variation u := by
  refine Fin.induction ?_ ?_ i
  · simp
  · intro j hj
    have hd : |u j.succ - u j.castSucc| ≤ variation u :=
      single_le_sum (fun k _ => abs_nonneg (u k.succ - u k.castSucc)) (mem_univ j)
    calc
      |u j.succ - u 0| ≤ |u j.succ - u j.castSucc| + |u j.castSucc - u 0| :=
        abs_sub_le _ _ _
      _ ≤ variation u + (j.castSucc.val : ℝ) * variation u := add_le_add hd hj
      _ = (j.succ.val : ℝ) * variation u := by simp; ring

theorem sublevel_node_bound {n : ℕ} {g K a b B : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) {u : Fin (n + 1) → ℝ}
    (hu : u ∈ sublevel g K h a b B) (i : Fin (n + 1)) :
    |u i| ≤ |a| + (n : ℝ) * sqrt (2 * YMEP.LatticeCoercivity.meshLength h * B / g) := by
  have hv := YMEP.LatticeCoercivity.variation_energy_bound h
    (fun j => u j.castSucc) (fun j => u j.succ) hg hK hh le_rfl hu.2
  change variation u ≤ _ at hv
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hd := (displacement_bound u i).trans
    (mul_le_mul hi hv (variation_nonneg u) (by positivity))
  have ha : u 0 = a := hu.1.1
  calc
    |u i| ≤ |u i - u 0| + |u 0| := by simpa using abs_add_le (u i - u 0) (u 0)
    _ ≤ (n : ℝ) * sqrt (2 * YMEP.LatticeCoercivity.meshLength h * B / g) + |a| := by
      rw [ha] at hd ⊢
      exact add_le_add hd le_rfl
    _ = _ := by ring

theorem sublevel_compact {n : ℕ} {g K : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (a b B : ℝ) :
    IsCompact (sublevel g K h a b B) := by
  let R := |a| + (n : ℝ) * sqrt (2 * YMEP.LatticeCoercivity.meshLength h * B / g)
  apply (isCompact_univ_pi (fun _ : Fin (n + 1) => isCompact_Icc (a := -R) (b := R))).of_isClosed_subset
    (sublevel_closed g K h a b B)
  intro u hu i _
  exact abs_le.mp (sublevel_node_bound hg hK h hh hu i)

/-- The sublevel radius is derived from the original action. The minimum
is global on the full real endpoint class, not just on an imposed box. -/
theorem attained_from_competitor {n : ℕ} {g K : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (v : Fin (n + 1) → ℝ) :
    ∃ u ∈ boundary (v 0) (v (Fin.last n)),
      energy g K h u ≤ energy g K h v ∧
      ∀ w ∈ boundary (v 0) (v (Fin.last n)), energy g K h u ≤ energy g K h w := by
  let a := v 0
  let b := v (Fin.last n)
  let B := energy g K h v
  have hv : v ∈ sublevel g K h a b B :=
    ⟨⟨rfl, rfl⟩, show energy g K h v ≤ B from le_rfl⟩
  obtain ⟨u, hu, hmin⟩ := (sublevel_compact hg hK h hh a b B).exists_isMinOn ⟨v, hv⟩
    (energy_continuous g K h).continuousOn
  refine ⟨u, hu.1, hu.2, ?_⟩
  intro w hw
  by_cases he : energy g K h w ≤ B
  · exact hmin ⟨hw, he⟩
  · exact hu.2.trans (le_of_lt (lt_of_not_ge he))

/-- Any real endpoints on a nonempty finite chain have an actual minimizer. -/
theorem attained_minimum {n : ℕ} (hn : 0 < n) {g K : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (a b : ℝ) :
    ∃ u ∈ boundary (n := n) a b,
      ∀ w ∈ boundary a b, energy g K h u ≤ energy g K h w := by
  let v : Fin (n + 1) → ℝ := fun i => if i = 0 then a else b
  have hlast : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro he; have := congrArg Fin.val he; simp at this; omega
  have h0 : v 0 = a := by simp [v]
  have hn' : v (Fin.last n) = b := by simp [v, hlast]
  obtain ⟨u, hu, _, hm⟩ := attained_from_competitor hg hK h hh v
  rw [h0, hn'] at hu hm
  exact ⟨u, hu, hm⟩

theorem energy_restrict {n : ℕ} (g K : ℝ) (h : Fin n → ℝ) (u : ℕ → ℝ) :
    energy g K h (fun i : Fin (n + 1) => u i.val) =
      YMEP.LatticeCoercivity.discreteEnergy g K h (fun i => u i.val) (fun i => u (i.val + 1)) := rfl

noncomputable def ofNodes {n : ℕ} (u : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n + 1 then u ⟨k, hk⟩ else u 0

@[simp] theorem ofNodes_at {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ofNodes u i.val = u i := by simp [ofNodes, i.isLt]

theorem energy_ofNodes {n : ℕ} (g K : ℝ) (h : Fin n → ℝ) (u : Fin (n + 1) → ℝ) :
    YMEP.LatticeCoercivity.discreteEnergy g K h (fun i => ofNodes u i.val)
      (fun i => ofNodes u (i.val + 1)) = energy g K h u := by
  have hl : (fun i : Fin n => ofNodes u i.val) = fun i => u i.castSucc := by
    funext i; exact ofNodes_at u i.castSucc
  have hr : (fun i : Fin n => ofNodes u (i.val + 1)) = fun i => u i.succ := by
    funext i; exact ofNodes_at u i.succ
  rw [hl, hr]
  rfl

/-- Attainment in the existing chain API, so it can feed the previously
proved original-lattice recovery and residual theorems directly. -/
theorem attained_chain_minimum {n : ℕ} (hn : 0 < n) {g K : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (a b : ℝ) :
    ∃ u : ℕ → ℝ, u 0 = a ∧ u n = b ∧
      ∀ v : ℕ → ℝ, v 0 = a → v n = b →
        YMEP.LatticeCoercivity.discreteEnergy g K h (fun i => u i.val) (fun i => u (i.val + 1)) ≤
        YMEP.LatticeCoercivity.discreteEnergy g K h (fun i => v i.val) (fun i => v (i.val + 1)) := by
  obtain ⟨u, hu, hmin⟩ := attained_minimum hn hg hK h hh a b
  refine ⟨ofNodes u, ?_, ?_, ?_⟩
  · exact (ofNodes_at u 0).trans hu.1
  · exact (ofNodes_at u (Fin.last n)).trans hu.2
  · intro v hv0 hvn
    rw [energy_ofNodes, ← energy_restrict]
    exact hmin (fun i => v i.val) ⟨hv0, hvn⟩

/-- The earlier recovery argument applies to actual global minimizers,
whose existence and comparison inequality are now derived. -/
theorem exists_minimizing_energy_limit {g H : ℝ} (hg : 0 < g)
    (n : ℕ → ℕ) (mesh t L : ℕ → ℝ) (hn : ∀ j, 0 < n j)
    (hh : ∀ j, 0 < mesh j) (hsmall : ∀ j, mesh j < 2 * sqrt g)
    (hH : ∀ j, mesh j ≤ H) (ht : ∀ j, 0 ≤ t j)
    (hL : ∀ j, YMEP.LatticeCoercivity.meshLength (fun _ : Fin (n j) => mesh j) ≤ L j)
    (ht0 : Tendsto t atTop (𝓝 0))
    (htop : Tendsto (fun j => t j * YMEP.LatticeBogomolny.recurrenceRatio g (mesh j) ^ n j)
      atTop atTop)
    (hmesh : Tendsto mesh atTop (𝓝 0))
    (herr : Tendsto (fun j => mesh j / 2 * sqrt
      (2 * L j * (8 * sqrt g + YMEP.LatticeBogomolny.recoveryError g H) / g)) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ → ℝ,
      (∀ j, u j 0 = YMEP.LatticeBogomolny.recurrenceProfile g (mesh j) (t j) 0 ∧
        u j (n j) = YMEP.LatticeBogomolny.recurrenceProfile g (mesh j) (t j) (n j)) ∧
      (∀ j v, v 0 = u j 0 → v (n j) = u j (n j) →
        YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => mesh j) (u j) ≤
        YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => mesh j) v) ∧
      Tendsto (fun j => YMEP.LatticeBogomolny.chainEnergy g
        (fun _ : Fin (n j) => mesh j) (u j)) atTop (𝓝 (8 * sqrt g)) := by
  let v := fun j => YMEP.LatticeBogomolny.recurrenceProfile g (mesh j) (t j)
  choose u hu0 hun hm using fun j => attained_chain_minimum (hn j) hg (show (0 : ℝ) ≤ 1 by norm_num)
    (fun _ : Fin (n j) => mesh j) (fun _ => hh j) (v j 0) (v j (n j))
  have hcomp : ∀ j, YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => mesh j) (u j) ≤
      YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin (n j) => mesh j) (v j) := by
    intro j
    exact hm j (v j) rfl rfl
  refine ⟨u, (fun j => ⟨hu0 j, hun j⟩), ?_, ?_⟩
  · intro j w hw0 hwn
    apply hm j w
    · exact hw0.trans (hu0 j)
    · exact hwn.trans (hun j)
  · exact YMEP.LatticeBogomolny.minimizing_energy_convergence hg n mesh t L u
      hh hsmall hH ht hL hu0 hun hcomp ht0 htop hmesh herr

/-- A local increment bound follows from the full nonnegative original
energy, including every substrate term. -/
theorem increment_bound {n : ℕ} {g K B mesh : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (hm : ∀ i, h i ≤ mesh)
    (u : Fin (n + 1) → ℝ) (hB : energy g K h u ≤ B) (i : Fin n) :
    |u i.succ - u i.castSucc| ≤ sqrt (2 * mesh * B / g) := by
  have hE0 := energy_nonneg hg.le hK h hh u
  have hB0 := hE0.trans hB
  have hgrad := YMEP.LatticeCoercivity.gradientSum_energy_bound h
    (fun j => u j.castSucc) (fun j => u j.succ) hg hK hh
  have hi : (u i.succ - u i.castSucc) ^ 2 / h i ≤
      YMEP.LatticeCoercivity.gradientSum h (fun j => u j.castSucc) (fun j => u j.succ) :=
    single_le_sum (fun j _ => div_nonneg (sq_nonneg _) (hh j).le) (mem_univ i)
  have hb : (u i.succ - u i.castSucc) ^ 2 / h i ≤ 2 * B / g := by
    exact hi.trans (hgrad.trans (by change 2 * energy g K h u / g ≤ _; gcongr))
  have hd : (u i.succ - u i.castSucc) ^ 2 ≤ (2 * B / g) * h i :=
    (div_le_iff₀ (hh i)).mp hb
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ ≤ (2 * B / g) * h i := hd
    _ ≤ (2 * B / g) * mesh := mul_le_mul_of_nonneg_left (hm i) (by positivity)
    _ = _ := by ring

/-- First crossing, without a monotonicity premise. -/
theorem first_crossing (u : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (h0 : u 0 < c) (hn : c ≤ u n) :
    ∃ i < n, u i < c ∧ c ≤ u (i + 1) := by
  have hex : ∃ k, k ≤ n ∧ c ≤ u k := ⟨n, le_rfl, hn⟩
  let k := Nat.find hex
  have hk : k ≤ n ∧ c ≤ u k := Nat.find_spec hex
  have hk0 : 0 < k := by
    by_contra he
    have he0 : k = 0 := by omega
    rw [he0] at hk
    linarith
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have hm := Nat.find_min hex (show k - 1 < Nat.find hex by change k - 1 < k; omega)
    have hle : k - 1 ≤ n := by omega
    exact lt_of_not_ge (fun hc => hm ⟨hle, hc⟩)
  · simpa [Nat.sub_add_cancel hk0] using hk.2

/-- A nearby actual node is selected by endpoint crossing and the original
energy. The level c need not be a vacuum or a prescribed node value. -/
theorem energy_selected_centre {n : ℕ} {g K B mesh c : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) (hm : ∀ i, h i ≤ mesh)
    (u : ℕ → ℝ)
    (hB : YMEP.LatticeCoercivity.discreteEnergy g K h (fun i => u i.val)
      (fun i => u (i.val + 1)) ≤ B)
    (h0 : u 0 < c) (hn : c ≤ u n) :
    ∃ i < n, |u i - c| ≤ sqrt (2 * mesh * B / g) := by
  obtain ⟨i, hi, hl, hr⟩ := first_crossing u n c h0 hn
  refine ⟨i, hi, ?_⟩
  have he := increment_bound hg hK h hh hm (fun j => u j.val) hB ⟨i, hi⟩
  have ho : u i ≤ u (i + 1) := hl.le.trans hr
  change |u (i + 1) - u i| ≤ sqrt (2 * mesh * B / g) at he
  rw [abs_of_nonneg (sub_nonneg.mpr ho)] at he
  rw [abs_of_nonpos (sub_nonpos.mpr hl.le)]
  linarith

theorem shifted_defect_le {g h : ℝ} (hh : 0 ≤ h) (u : ℕ → ℝ)
    (k m n : ℕ) (hkn : k + m ≤ n) :
    YMEP.LatticeResidual.chainDefect g (fun _ : Fin m => h) (fun i => u (k + i)) ≤
      YMEP.LatticeResidual.chainDefect g (fun _ : Fin n => h) u := by
  let f := fun i => YMEP.LatticeResidual.cellDefect g h (u i) (u (i + 1))
  have hid : YMEP.LatticeResidual.chainDefect g (fun _ : Fin (k + m) => h) u =
      YMEP.LatticeResidual.chainDefect g (fun _ : Fin k => h) u +
      YMEP.LatticeResidual.chainDefect g (fun _ : Fin m => h) (fun i => u (k + i)) := by
    unfold YMEP.LatticeResidual.chainDefect
    rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f,
      Fin.sum_univ_eq_sum_range (fun i => YMEP.LatticeResidual.cellDefect g h
        (u (k + i)) (u (k + (i + 1))))]
    simpa [f, Nat.add_assoc] using sum_range_add f k m
  have h0 := YMEP.LatticeResidual.chainDefect_nonneg g (fun _ : Fin k => h) u (fun _ => hh)
  have hp := YMEP.LatticeResidual.chainDefect_prefix_le (g := g) (fun _ => h) u (fun _ => hh) hkn
  linarith

/-- Translate the already proved nodal estimate to the actual selected
centre; its subchain residual is controlled by the whole original chain. -/
theorem centred_profile_bound {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (u : ℕ → ℝ)
    (k m n : ℕ) (hkn : k + m ≤ n) :
    (u (k + m) - YMEP.KinkVariational.profile g ((m : ℝ) * h)) ^ 2 ≤
      exp (YMEP.KinkResidual.growth g * ((m : ℝ) * h)) *
        ((u k - π) ^ 2 + YMEP.LatticeResidual.chainDefect g (fun _ : Fin n => h) u / sqrt g) := by
  have he := YMEP.LatticeResidual.nodal_profile_bound hg (fun _ => h) (fun i => u (k + i))
    (fun _ => hh) m
  have hpos : YMEP.LatticeResidual.position (fun _ => h) m = (m : ℝ) * h := by
    simp [YMEP.LatticeResidual.position]
  simp only [hpos, Nat.add_zero] at he
  apply he.trans
  have hd := shifted_defect_le (g := g) hh.le u k m n hkn
  gcongr

/-- The first crossing supplies the initial error in the profile estimate.
No independently prescribed centred value is needed. -/
theorem exists_centred_profile_bound {g h B : ℝ} (hg : 0 < g) (hh : 0 < h)
    (u : ℕ → ℝ) (n : ℕ)
    (hB : YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h) u ≤ B)
    (h0 : u 0 < π) (hn : π ≤ u n) :
    ∃ k < n, ∀ m, k + m ≤ n →
      (u (k + m) - YMEP.KinkVariational.profile g ((m : ℝ) * h)) ^ 2 ≤
        exp (YMEP.KinkResidual.growth g * ((m : ℝ) * h)) *
          (2 * h * B / g + YMEP.LatticeResidual.chainDefect g (fun _ : Fin n => h) u / sqrt g) := by
  obtain ⟨k, hk, he⟩ := energy_selected_centre hg (show (0 : ℝ) ≤ 1 by norm_num)
    (fun _ : Fin n => h) (fun _ => hh) (fun _ => le_rfl) u hB h0 hn
  have hE0 := YMEP.LatticeCoercivity.energy_nonneg (fun _ : Fin n => h)
    (fun i => u i.val) (fun i => u (i.val + 1)) hg.le (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => hh)
  have hB0 : 0 ≤ B := hE0.trans hB
  have hsq : (u k - π) ^ 2 ≤ 2 * h * B / g := by
    have hs := (sq_le_sq₀ (abs_nonneg (u k - π)) (sqrt_nonneg (2 * h * B / g))).mpr he
    simpa only [sq_abs, Real.sq_sqrt (show 0 ≤ 2 * h * B / g by positivity)] using hs
  refine ⟨k, hk, ?_⟩
  intro m hmn
  exact (centred_profile_bound hg hh u k m n hmn).trans
    (mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) (exp_pos _).le)

/-- Centre convergence is now selected from endpoint crossing and the
original uniform energy bound, rather than supplied as a separate limit. -/
theorem selected_centre_convergence {g K B c : ℝ} (hg : 0 < g) (hK : 0 ≤ K)
    (n : ℕ → ℕ) (h : (j : ℕ) → Fin (n j) → ℝ) (mesh : ℕ → ℝ)
    (u : ℕ → ℕ → ℝ)
    (hh : ∀ j i, 0 < h j i) (hm : ∀ j i, h j i ≤ mesh j)
    (hB : ∀ j, YMEP.LatticeCoercivity.discreteEnergy g K (h j)
      (fun i => u j i.val) (fun i => u j (i.val + 1)) ≤ B)
    (h0 : ∀ j, u j 0 < c) (hn : ∀ j, c ≤ u j (n j))
    (ht : Tendsto mesh atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, (∀ j, i j < n j) ∧
      Tendsto (fun j => u j (i j)) atTop (𝓝 c) := by
  choose i hi he using fun j => energy_selected_centre hg hK (h j) (hh j) (hm j)
    (u j) (hB j) (h0 j) (hn j)
  refine ⟨i, hi, ?_⟩
  have hr : Tendsto (fun j => sqrt (2 * mesh j * B / g)) atTop (𝓝 0) := by
    have hlin := (((ht.const_mul 2).mul_const B).div_const g)
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hlin
  have hz : Tendsto (fun j => |u j (i j) - c|) atTop (𝓝 0) :=
    squeeze_zero (fun j => abs_nonneg _) he hr
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hz)

/-- The recovery comparison now supplies a selected centre and convergence
on every covered window to its right. No profile, energy or centre limit
is assumed. Actual minimizers satisfy the comparison by attainment above. -/
theorem centred_recovery_profile_convergence {g H R : ℝ} (hg : 0 < g)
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
    ∃ k : ℕ → ℕ, (∀ j, k j < n j) ∧
      ∀ m : ℕ → ℕ, (∀ j, k j + m j ≤ n j) → (∀ j, (m j : ℝ) * h j ≤ R) →
        Tendsto (fun j => u j (k j + m j) -
          YMEP.KinkVariational.profile g ((m j : ℝ) * h j)) atTop (𝓝 0) := by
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
  choose k hk hb using fun j => exists_centred_profile_bound hg (hh j) (u j) (n j)
    (hB j) (hbelow j) (habove j)
  refine ⟨k, hk, ?_⟩
  intro m hm hR
  let d := fun j => 2 * YMEP.LatticeBogomolny.recoveryError g (h j) + h j * sqrt (2 * L j * B / g)
  let ε := fun j => 2 * h j * B / g + d j / sqrt g
  have hd : ∀ j, YMEP.LatticeResidual.chainDefect g (fun _ : Fin (n j) => h j) (u j) ≤ d j := by
    intro j
    exact YMEP.LatticeResidual.recovery_defect_bound hg (hh j) (hsmall j) (hH j) (ht j)
      (n j) (u j) (hL j) (hleft j) (hright j) (hcomp j)
  have hd0 : ∀ j, 0 ≤ d j := fun j =>
    (YMEP.LatticeResidual.chainDefect_nonneg g (fun _ : Fin (n j) => h j) (u j)
      (fun _ => (hh j).le)).trans (hd j)
  have he0 : ∀ j, 0 ≤ ε j := by
    intro j
    have hj := hh j
    have hdj := hd0 j
    dsimp [ε]
    positivity
  have hrate : 0 ≤ YMEP.KinkResidual.growth g := by unfold YMEP.KinkResidual.growth; positivity
  have hbound : ∀ j, (u j (k j + m j) - YMEP.KinkVariational.profile g ((m j : ℝ) * h j)) ^ 2 ≤
      exp (YMEP.KinkResidual.growth g * R) * ε j := by
    intro j
    have he := hb j (m j) (hm j)
    have hcoef : 2 * h j * B / g +
        YMEP.LatticeResidual.chainDefect g (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (hd j) (sqrt_nonneg g))
    exact he.trans ((mul_le_mul_of_nonneg_left hcoef (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hR j) hrate)) (he0 j)))
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa [d, B] using ((YMEP.LatticeBogomolny.recovery_error_tendsto hmesh).const_mul 2).add hrefine
  have helim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ((((hmesh.const_mul 2).mul_const B).div_const g).add (hdlim.div_const (sqrt g)))
  have hlim : Tendsto (fun j => exp (YMEP.KinkResidual.growth g * R) * ε j) atTop (𝓝 0) := by
    simpa only [mul_zero] using helim.const_mul (exp (YMEP.KinkResidual.growth g * R))
  have hs : Tendsto (fun j => sqrt (exp (YMEP.KinkResidual.growth g * R) * ε j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim
  apply squeeze_zero_norm (fun j => ?_) hs
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hbound j)

end YMEP.LatticeAdmissibility
