import YMEP.LatticeTwoSided
import YMEP.KinkDarboux
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Original lattice Hessian and continuum kink-form consistency

RSSET: Süli, https://people.maths.ox.ac.uk/suli/fem.pdf , §§2.1–2.3,3.4;
Connors, https://www2.math.uconn.edu/~connors/math5520s16/lecture26.pdf .
Transfer affine stiffness matching and quadrature-form consistency only.
All scales are the original local g,h. No positive spectral gap or
resolvent/scattering convergence is inferred from consistency alone.
-/

namespace YMEP.LatticeHessian

open Real Finset Filter
open scoped Topology

noncomputable def cellForm (g h a α β : ℝ) : ℝ :=
  g / h * (β - α) ^ 2 + h * cos a * α ^ 2

noncomputable def cellFirst (g h a b α β t : ℝ) : ℝ :=
  g / h * (b - a + t * (β - α)) * (β - α) + h * sin (a + t * α) * α

/-- First variation of the original full-cosine cell, not a modified
lattice or an assumed independent fluctuation model. -/
theorem cell_first (g h a b α β t : ℝ) :
    HasDerivAt (fun s => YMEP.LatticeContinuum.cellDiscrete g 1 h
      (a + s * α) (b + s * β)) (cellFirst g h a b α β t) t := by
  have hd : HasDerivAt (fun s : ℝ => b - a + s * (β - α)) (β - α) t := by
    simpa using ((hasDerivAt_id t).mul_const (β - α)).const_add (b - a)
  have ha : HasDerivAt (fun s : ℝ => a + s * α) α t := by
    simpa using ((hasDerivAt_id t).mul_const α).const_add a
  convert ((hd.pow 2).const_mul (g / (2 * h))).add
    ((ha.cos.const_sub 1).const_mul h) using 1 <;>
    first | (funext s; dsimp [YMEP.LatticeContinuum.cellDiscrete,
      YMEP.LatticeContinuum.potential]; ring) | (dsimp [cellFirst]; ring)

/-- The Hessian retains both the elastic scale g/h and the onsite h. -/
theorem cell_second (g h a b α β : ℝ) :
    HasDerivAt (cellFirst g h a b α β) (cellForm g h a α β) 0 := by
  have hd : HasDerivAt (fun t : ℝ => b - a + t * (β - α)) (β - α) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (β - α)).const_add (b - a)
  have ha : HasDerivAt (fun t : ℝ => a + t * α) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add a
  convert ((hd.const_mul (g / h)).mul_const (β - α)).add
    ((ha.sin.const_mul h).mul_const α) using 1 <;>
    first | rfl | (dsimp [cellForm]; simp; ring)

noncomputable def chainForm (g h : ℝ) (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, cellForm g h (u i) (v i) (v (i.val + 1))

noncomputable def chainFirst (g h : ℝ) (n : ℕ) (u v : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, cellFirst g h (u i) (u (i.val + 1)) (v i) (v (i.val + 1)) t

theorem chain_first (g h : ℝ) (n : ℕ) (u v : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h)
      (fun i => u i + s * v i)) (chainFirst g h n u v t) t := by
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
    (fun (i : Fin n) _ => cell_first g h (u i) (u (i.val + 1)) (v i) (v (i.val + 1)) t)
  convert hd using 1 <;> rfl

theorem chain_second (g h : ℝ) (n : ℕ) (u v : ℕ → ℝ) :
    HasDerivAt (chainFirst g h n u v) (chainForm g h n u v) 0 := by
  exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
    (fun (i : Fin n) _ => cell_second g h (u i) (u (i.val + 1)) (v i) (v (i.val + 1)))

/-- Endpoint-preserving perturbations lie in the original boundary class. -/
theorem perturbation_endpoints (u v : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (h0 : v 0 = 0) (hn : v n = 0) :
    u 0 + t * v 0 = u 0 ∧ u n + t * v n = u n := by simp [h0, hn]

/-- Exact finite-difference integration by parts, retaining the right
boundary term; natural subtraction at0 yields the left boundary stencil. -/
theorem summation_by_parts (v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (v (i + 1) - v i) ^ 2) =
      (∑ i ∈ range n, v i * (2 * v i - v (i + 1) - v (i - 1))) +
        v n * (v n - v (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    simp only [Nat.add_sub_cancel]
    ring

noncomputable def operator (g h : ℝ) (u v : ℕ → ℝ) (i : ℕ) : ℝ :=
  -g / h ^ 2 * (v (i + 1) - 2 * v i + v (i - 1)) + cos (u i) * v i

/-- Exact operator identity when the right endpoint vanishes. For a zero
left endpoint its boundary-stencil contribution also vanishes, leaving
the Dirichlet interior second-difference form with physical normalization. -/
theorem chainForm_operator {h : ℝ} (hh : h ≠ 0) (g : ℝ)
    (u v : ℕ → ℝ) (n : ℕ) (hn : v n = 0) :
    chainForm g h n u v = ∑ i : Fin n, h * v i * operator g h u v i := by
  have hs := summation_by_parts v n
  rw [hn, zero_mul, add_zero] at hs
  unfold chainForm cellForm
  rw [sum_add_distrib, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (v (i + 1) - v i) ^ 2), hs]
  rw [← Fin.sum_univ_eq_sum_range (fun i => v i * (2 * v i - v (i + 1) - v (i - 1))),
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold operator
  field_simp
  ring

noncomputable def referenceCell (g h α β : ℝ) : ℝ :=
  g / h * (β - α) ^ 2 + h * α ^ 2

noncomputable def referenceNorm (g h : ℝ) (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, referenceCell g h (v i) (v (i.val + 1))

theorem referenceCell_nonneg {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (α β : ℝ) :
    0 ≤ referenceCell g h α β := by unfold referenceCell; positivity

theorem referenceNorm_nonneg {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (n : ℕ) (v : ℕ → ℝ) :
    0 ≤ referenceNorm g h n v :=
  sum_nonneg fun _ _ => referenceCell_nonneg hg hh _ _

/-- Dimensionless consistency factor: no auxiliary length is chosen. -/
noncomputable def errorFactor (g h η : ℝ) : ℝ := η + 3 * h / sqrt g + h ^ 2 / g

/-- Continuum kink Hessian evaluated on the actual affine perturbation. -/
noncomputable def continuumCell (g h s α β : ℝ) : ℝ :=
  h * ∫ t in (0 : ℝ)..1,
    g * ((β - α) / h) ^ 2 + cos (YMEP.KinkVariational.profile g (s + h * t)) *
      YMEP.LatticeContinuum.affine α β t ^ 2

theorem kink_coefficient_bound {g h t : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (s a η : ℝ)
    (ha : |a - YMEP.KinkVariational.profile g s| ≤ η) :
    |cos a - cos (YMEP.KinkVariational.profile g (s + h * t))| ≤ η + 2 * h / sqrt g := by
  have hp := YMEP.LatticeResidual.kink_profile_lipschitz hg s (s + h * t)
  have he : |s + h * t - s| ≤ h := by
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hh ht)]
    exact mul_le_of_le_one_right hh ht1
  have hcos := abs_cos_sub_cos_le a (YMEP.KinkVariational.profile g (s + h * t))
  have htri := abs_sub_le a (YMEP.KinkVariational.profile g s)
    (YMEP.KinkVariational.profile g (s + h * t))
  rw [abs_sub_comm (YMEP.KinkVariational.profile g s)] at htri
  have hpb := hp.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 / sqrt g))
  calc _ ≤ |a - YMEP.KinkVariational.profile g (s + h * t)| := hcos
       _ ≤ η + (2 / sqrt g) * h := htri.trans (add_le_add ha hpb)
       _ = _ := by ring

/-- Affine test-field quadrature error, without a small-amplitude premise. -/
theorem affine_square_error {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (α β : ℝ) :
    |YMEP.LatticeContinuum.affine α β t ^ 2 - α ^ 2| ≤
      2 * |α| * |β - α| + (β - α) ^ 2 := by
  let d := (β - α) * t
  have hd : |d| ≤ |β - α| := by
    dsimp [d]
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right (abs_nonneg _) ht1
  have hs : d ^ 2 ≤ (β - α) ^ 2 := (sq_le_sq).mpr hd
  have he : YMEP.LatticeContinuum.affine α β t ^ 2 - α ^ 2 = 2 * α * d + d ^ 2 := by
    dsimp [YMEP.LatticeContinuum.affine, d]
    ring
  rw [he]
  calc |2 * α * d + d ^ 2| ≤ |2 * α * d| + |d ^ 2| := abs_add_le _ _
       _ = 2 * |α| * |d| + d ^ 2 := by rw [abs_mul, abs_mul, abs_pow, sq_abs]; norm_num
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) hs

/-- Young's inequality scaled by the kink width sqrt(g), so all mesh
factors are dimensionless and no independent physical length is added. -/
theorem scaled_young {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (α d : ℝ) :
    2 * |α| * |d| ≤ h / sqrt g * α ^ 2 + sqrt g / h * d ^ 2 := by
  have hr := sqrt_pos.mpr hg
  have he : h / sqrt g * α ^ 2 + sqrt g / h * d ^ 2 =
      (h ^ 2 * α ^ 2 + g * d ^ 2) / (h * sqrt g) := by
    field_simp
    nlinarith [Real.sq_sqrt hg.le]
  rw [he]
  apply (le_div_iff₀ (mul_pos hh hr)).mpr
  have hs := sq_nonneg (h * |α| - sqrt g * |d|)
  simp only [sub_sq, mul_pow, sq_abs, Real.sq_sqrt hg.le] at hs
  nlinarith

/-- Pointwise potential-form consistency; a zero nodal test value does
not require a background estimate at that node. -/
theorem potential_form_error {g h t η : ℝ} (hg : 0 < g) (hh : 0 < h)
    (_hη : 0 ≤ η) (ht : 0 ≤ t) (ht1 : t ≤ 1) (s a α β : ℝ)
    (ha : α ≠ 0 → |a - YMEP.KinkVariational.profile g s| ≤ η) :
    |cos a * α ^ 2 - cos (YMEP.KinkVariational.profile g (s + h * t)) *
      YMEP.LatticeContinuum.affine α β t ^ 2| ≤
        (η + 3 * h / sqrt g) * α ^ 2 + (sqrt g / h + 1) * (β - α) ^ 2 := by
  let c := cos (YMEP.KinkVariational.profile g (s + h * t))
  let z := YMEP.LatticeContinuum.affine α β t
  have hfirst : |(cos a - c) * α ^ 2| ≤ (η + 2 * h / sqrt g) * α ^ 2 := by
    by_cases hz : α = 0
    · simp [hz]
    · rw [abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (kink_coefficient_bound hg hh.le ht ht1 s a η (ha hz)) (sq_nonneg α)
  have hsecond : |c * (α ^ 2 - z ^ 2)| ≤ 2 * |α| * |β - α| + (β - α) ^ 2 := by
    rw [abs_mul]
    have hc : |c| ≤ 1 := abs_cos_le_one _
    have hs := affine_square_error ht ht1 α β
    rw [abs_sub_comm] at hs
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hs
  have he : cos a * α ^ 2 - c * z ^ 2 = (cos a - c) * α ^ 2 + c * (α ^ 2 - z ^ 2) := by ring
  change |cos a * α ^ 2 - c * z ^ 2| ≤ _
  rw [he]
  have hy := scaled_young hg hh α (β - α)
  have hb := (abs_add_le ((cos a - c) * α ^ 2) (c * (α ^ 2 - z ^ 2))).trans
    (add_le_add hfirst hsecond)
  ring_nf at hy hb ⊢
  linarith

/-- Exact affine elastic matching for the actual continuum Hessian. -/
theorem continuumCell_split {h : ℝ} (hh : h ≠ 0) (g s α β : ℝ) :
    continuumCell g h s α β = g / h * (β - α) ^ 2 + h *
      ∫ t in (0 : ℝ)..1, cos (YMEP.KinkVariational.profile g (s + h * t)) *
        YMEP.LatticeContinuum.affine α β t ^ 2 := by
  have hc : Continuous (fun t : ℝ => cos (YMEP.KinkVariational.profile g (s + h * t)) *
      YMEP.LatticeContinuum.affine α β t ^ 2) := by
    unfold YMEP.KinkVariational.profile YMEP.FK.kink YMEP.LatticeContinuum.affine
    fun_prop
  unfold continuumCell
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, one_smul, mul_add]
  field_simp

/-- Cellwise consistency in the original mass-plus-elastic reference norm. -/
theorem cell_form_error {g h η : ℝ} (hg : 0 < g) (hh : 0 < h) (hη : 0 ≤ η)
    (s a α β : ℝ) (ha : α ≠ 0 → |a - YMEP.KinkVariational.profile g s| ≤ η) :
    |cellForm g h a α β - continuumCell g h s α β| ≤
      errorFactor g h η * referenceCell g h α β := by
  let f := fun t : ℝ => cos a * α ^ 2 - cos (YMEP.KinkVariational.profile g (s + h * t)) *
    YMEP.LatticeContinuum.affine α β t ^ 2
  let C := (η + 3 * h / sqrt g) * α ^ 2 + (sqrt g / h + 1) * (β - α) ^ 2
  have hc : Continuous f := by
    dsimp [f]
    unfold YMEP.KinkVariational.profile YMEP.FK.kink YMEP.LatticeContinuum.affine
    fun_prop
  have hid : cellForm g h a α β - continuumCell g h s α β = h * ∫ t in (0 : ℝ)..1, f t := by
    rw [continuumCell_split hh.ne']
    dsimp [cellForm, f]
    rw [intervalIntegral.integral_sub intervalIntegrable_const]
    · simp
      ring
    · have hq : Continuous (fun t : ℝ => cos (YMEP.KinkVariational.profile g (s + h * t)) *
          YMEP.LatticeContinuum.affine α β t ^ 2) := by
        unfold YMEP.KinkVariational.profile YMEP.FK.kink YMEP.LatticeContinuum.affine
        fun_prop
      exact hq.intervalIntegrable 0 1
  have hi : |∫ t in (0 : ℝ)..1, f t| ≤ C := by
    calc _ ≤ ∫ t in (0 : ℝ)..1, |f t| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
         _ ≤ ∫ _t in (0 : ℝ)..1, C := by
           apply intervalIntegral.integral_mono_on (by norm_num) (hc.abs.intervalIntegrable 0 1)
             intervalIntegrable_const
           intro t ht
           exact potential_form_error hg hh hη ht.1 ht.2 s a α β ha
         _ = C := by simp
  rw [hid, abs_mul, abs_of_pos hh]
  apply (mul_le_mul_of_nonneg_left hi hh.le).trans
  have hr := sqrt_pos.mpr hg
  have hs : h * (sqrt g / h + 1) * (β - α) ^ 2 =
      (h / sqrt g + h ^ 2 / g) * (g / h * (β - α) ^ 2) := by
    field_simp
    nlinarith [Real.sq_sqrt hg.le]
  have he : h * C = (η + 3 * h / sqrt g) * (h * α ^ 2) +
      (h / sqrt g + h ^ 2 / g) * (g / h * (β - α) ^ 2) := by
    dsimp [C]
    rw [mul_add, ← hs]
    ring
  rw [he]
  have hm : η + 3 * h / sqrt g ≤ errorFactor g h η := by
    unfold errorFactor
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg h) hg.le)
  have hd : h / sqrt g + h ^ 2 / g ≤ errorFactor g h η := by
    unfold errorFactor
    have hp : 0 ≤ h / sqrt g := by positivity
    ring_nf at hp ⊢
    linarith
  calc _ ≤ errorFactor g h η * (h * α ^ 2) + errorFactor g h η * (g / h * (β - α) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
            (mul_le_mul_of_nonneg_right hd (by positivity))
       _ = _ := by unfold referenceCell; ring

noncomputable def continuumForm (g h : ℝ) (n k : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ i : Fin n, continuumCell g h (((i : ℝ) - k) * h) (v i) (v (i.val + 1))

/-- The original Hessian and continuum kink form on the same affine
perturbation differ by an explicit mesh/background consistency term. -/
theorem chain_form_error {g h η : ℝ} (hg : 0 < g) (hh : 0 < h) (hη : 0 ≤ η)
    (n k : ℕ) (u v : ℕ → ℝ)
    (ha : ∀ i : Fin n, v i ≠ 0 →
      |u i - YMEP.KinkVariational.profile g (((i : ℝ) - k) * h)| ≤ η) :
    |chainForm g h n u v - continuumForm g h n k v| ≤
      errorFactor g h η * referenceNorm g h n v := by
  unfold chainForm continuumForm referenceNorm
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    cell_form_error hg hh hη (((i : ℝ) - k) * h) (u i) (v i) (v (i.val + 1)) (ha i))

/-- Round12's original-energy-selected profile error supplies the
background coefficient for every compactly supported lattice variation. -/
theorem compact_chain_form_error {g h R ε : ℝ} (hg : 0 < g) (hh : 0 < h)
    (n k : ℕ) (u v : ℕ → ℝ) (hk : k ≤ n)
    (hε : (u k - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin n => h) u / sqrt g ≤ ε)
    (hsupp : ∀ i : Fin n, v i ≠ 0 → |((i : ℝ) - k) * h| ≤ R) :
    |chainForm g h n u v - continuumForm g h n k v| ≤
      errorFactor g h (sqrt (exp (YMEP.KinkResidual.growth g * R) * ε)) *
        referenceNorm g h n v := by
  apply chain_form_error hg hh (sqrt_nonneg _) n k u v
  intro i hi
  exact YMEP.LatticeTwoSided.compact_profile_bound hg hh u k i n hk i.isLt.le
    (hsupp i hi) hε

theorem errorFactor_nonneg {g h η : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hη : 0 ≤ η) :
    0 ≤ errorFactor g h η := by unfold errorFactor; positivity

/-- Consistency tends to zero for all varying compactly supported test
fields with a uniform original mass-plus-elastic reference bound. No test
field convergence is assumed in this comparison on the same interpolants. -/
theorem compact_form_convergence {g R B : ℝ} (hg : 0 < g)
    (n k : ℕ → ℕ) (h ε : ℕ → ℝ) (u v : ℕ → ℕ → ℝ)
    (hh : ∀ j, 0 < h j) (hk : ∀ j, k j ≤ n j)
    (hε : ∀ j, (u j (k j) - π) ^ 2 + YMEP.LatticeResidual.chainDefect g
      (fun _ : Fin (n j) => h j) (u j) / sqrt g ≤ ε j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hmesh : Tendsto h atTop (𝓝 0))
    (hsupp : ∀ j (i : Fin (n j)), v j i ≠ 0 → |((i : ℝ) - k j) * h j| ≤ R)
    (hB : ∀ j, referenceNorm g (h j) (n j) (v j) ≤ B) :
    Tendsto (fun j => chainForm g (h j) (n j) (u j) (v j) -
      continuumForm g (h j) (n j) (k j) (v j)) atTop (𝓝 0) := by
  let η := fun j => sqrt (exp (YMEP.KinkResidual.growth g * R) * ε j)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa [η, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      (by simpa using hεlim.const_mul (exp (YMEP.KinkResidual.growth g * R)))
  have hfac : Tendsto (fun j => errorFactor g (h j) (η j)) atTop (𝓝 0) := by
    simpa [errorFactor] using (hη.add ((hmesh.const_mul 3).div_const (sqrt g))).add
      ((hmesh.pow 2).div_const g)
  have hlim : Tendsto (fun j => errorFactor g (h j) (η j) * B) atTop (𝓝 0) := by
    simpa using hfac.mul_const B
  apply squeeze_zero_norm (fun j => ?_) hlim
  rw [Real.norm_eq_abs]
  exact (compact_chain_form_error hg (hh j) (n j) (k j) (u j) (v j) (hk j) (hε j) (hsupp j)).trans
    (mul_le_mul_of_nonneg_left (hB j) (errorFactor_nonneg hg.le (hh j).le (sqrt_nonneg _)))

/-- Match the physical kink potential with the already verified Darboux
factorization, restoring κ=1/sqrt(g) rather than setting its width to1. -/
theorem physical_potential {g : ℝ} (hg : 0 < g) (x : ℝ) :
    g * YMEP.KinkDarboux.V (1 / sqrt g) x = cos (YMEP.KinkVariational.profile g x) := by
  have hr := sqrt_pos.mpr hg
  have hx : 1 / sqrt g * x = x / sqrt g := by ring
  unfold YMEP.KinkDarboux.V YMEP.KinkVariational.profile
  rw [hx]
  have he : g * (1 / sqrt g) ^ 2 = 1 := by
    field_simp
    exact (Real.sq_sqrt hg.le).symm
  rw [← mul_assoc, he, one_mul]

/-- The physical continuum differential expression is exactly g A†A,
with all complex field types and derivative hypotheses retained. -/
theorem physical_factor {g : ℝ} (hg : 0 < g) {f f₁ : ℝ → ℂ} {f₂ : ℂ} (x : ℝ)
    (hf : ∀ y, HasDerivAt f (f₁ y) y) (hf₁ : HasDerivAt f₁ f₂ x) :
    (g : ℂ) * YMEP.KinkDarboux.Adjoint (1 / sqrt g) (YMEP.KinkDarboux.A (1 / sqrt g) f) x =
      -(g : ℂ) * f₂ + (cos (YMEP.KinkVariational.profile g x) : ℂ) * f x := by
  rw [YMEP.KinkDarboux.factor_kink (1 / sqrt g) x hf hf₁]
  have hv : (g : ℂ) * (YMEP.KinkDarboux.V (1 / sqrt g) x : ℂ) =
      (cos (YMEP.KinkVariational.profile g x) : ℂ) := by
    exact_mod_cast physical_potential hg x
  linear_combination hv * f x

/-- Actual global minimizers are stationary along every perturbation
in the original fixed-endpoint class. -/
theorem stationary_at_minimum (g h : ℝ) (n : ℕ) (u v : ℕ → ℝ)
    (hmin : ∀ w : ℕ → ℝ, w 0 = u 0 → w n = u n →
      YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h) u ≤
        YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h) w)
    (h0 : v 0 = 0) (hn : v n = 0) : chainFirst g h n u v 0 = 0 := by
  have hm : IsLocalMin (fun t => YMEP.LatticeBogomolny.chainEnergy g (fun _ : Fin n => h)
      (fun i => u i + t * v i)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using hmin (fun i => u i + t * v i) (by simp [h0]) (by simp [hn])
  have hz := hm.deriv_eq_zero
  rw [(chain_first g h n u v 0).deriv] at hz
  exact hz

/-- The reconstructed continuum cell is exactly the quadratic form of
the existing Darboux Schrödinger operator with its local stiffness restored. -/
theorem continuumCell_darboux {g : ℝ} (hg : 0 < g) (h s α β : ℝ) :
    continuumCell g h s α β = g * h * ∫ t in (0 : ℝ)..1,
      ((β - α) / h) ^ 2 + YMEP.KinkDarboux.V (1 / sqrt g) (s + h * t) *
        YMEP.LatticeContinuum.affine α β t ^ 2 := by
  unfold continuumCell
  rw [mul_comm g h, mul_assoc]
  have hi := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) g
    (fun t : ℝ => ((β - α) / h) ^ 2 + YMEP.KinkDarboux.V (1 / sqrt g) (s + h * t) *
      YMEP.LatticeContinuum.affine α β t ^ 2) (a := 0) (b := 1)
  rw [← hi]
  apply congrArg (fun z : ℝ => h * z)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← physical_potential hg (s + h * t)]
  ring

/-- Original recovery/refinement data give both domain coverage and
quadratic-form matching for the actual selected finite-chain profiles. -/
theorem recovery_hessian_matching {g H : ℝ} (hg : 0 < g)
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
      (∀ (R B : ℝ) (v : ℕ → ℕ → ℝ),
        (∀ j (i : Fin (n j)), v j i ≠ 0 → |((i : ℝ) - k j) * h j| ≤ R) →
        (∀ j, referenceNorm g (h j) (n j) (v j) ≤ B) →
        Tendsto (fun j => chainForm g (h j) (n j) (u j) (v j) -
          continuumForm g (h j) (n j) (k j) (v j)) atTop (𝓝 0)) := by
  obtain ⟨k, ε, hk, hε, hεlim⟩ := YMEP.LatticeTwoSided.selected_recovery_control hg
    n h t L u hh hsmall hH ht hL hleft hright hcomp hbelow habove hmesh hrefine
  obtain ⟨hl, hr⟩ := YMEP.LatticeTwoSided.recovery_endpoint_limits n h t u hleft hright ht0 htop
  refine ⟨k, hk, ?_, ?_⟩
  · intro R
    exact YMEP.LatticeTwoSided.vacuum_endpoints_force_coverage hg n k h ε u hh
      (fun j => (hk j).le) hε hεlim hl hr R
  · intro R B v hsupp hB
    exact compact_form_convergence hg n k h ε u v hh (fun j => (hk j).le)
      hε hεlim hmesh hsupp hB

end YMEP.LatticeHessian
