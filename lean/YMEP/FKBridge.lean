import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import YMEP.StrandEquation

/-!
# YMEP.FKBridge — Frenkel–Kontorova / sine-Gordon statements

Statements proved: `kink_hasDerivAt`, `sin_half_kink`, `cos_half_kink`, `kink_sg`, `bps_density`, `kink_energy_g`, `tail_*`, `sinh_vs_cosh_inv_sq`,
`breather_*` (the breather partial differential equation reduces to a polynomial identity in `sin ωt`, `cos ωt`, `sech κx`, `tanh κx`),
`breather_slip_cancel`.
-/

namespace YMEP.FK

open Real Filter

/-- the sine-Gordon kink `φ(x) = 4 arctan(eˣ)`. -/
noncomputable def kink (x : ℝ) : ℝ := 4 * arctan (exp x)

/-- `sech x = 1 / cosh x`. -/
noncomputable def sech (x : ℝ) : ℝ := 1 / cosh x

theorem kink_hasDerivAt (x : ℝ) : HasDerivAt kink (2 * sech x) x := by
  have h := ((hasDerivAt_exp x).arctan).const_mul 4
  have e : 2 * sech x = 4 * (1 / (1 + exp x ^ 2) * exp x) := by
    unfold sech
    have hc : cosh x = (exp x + exp (-x)) / 2 := Real.cosh_eq x
    have hpos : 0 < exp x := exp_pos x
    rw [hc, exp_neg]
    field_simp
    ring
  rw [e]
  exact h

theorem sin_half_kink (x : ℝ) : sin (kink x / 2) = sech x := by
  have e : kink x / 2 = 2 * arctan (exp x) := by unfold kink; ring
  rw [e, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hp : 0 < exp x := exp_pos x
  have hs : (√(1 + exp x ^ 2)) ^ 2 = 1 + exp x ^ 2 := Real.sq_sqrt (by positivity)
  have hne : √(1 + exp x ^ 2) ≠ 0 := by positivity
  unfold sech
  have hc : cosh x = (exp x + exp (-x)) / 2 := Real.cosh_eq x
  rw [hc, exp_neg]
  field_simp
  nlinarith [hs]

theorem cos_half_kink (x : ℝ) : cos (kink x / 2) = -tanh x := by
  have e : kink x / 2 = 2 * arctan (exp x) := by unfold kink; ring
  rw [e, Real.cos_two_mul, Real.cos_sq_arctan, Real.tanh_eq_sinh_div_cosh]
  have hp : 0 < exp x := exp_pos x
  have hc : cosh x = (exp x + exp (-x)) / 2 := Real.cosh_eq x
  have hs : sinh x = (exp x - exp (-x)) / 2 := Real.sinh_eq x
  rw [hc, hs, exp_neg]
  field_simp
  ring

theorem sech_hasDerivAt (x : ℝ) : HasDerivAt sech (-(sech x * tanh x)) x := by
  have h := (Real.hasDerivAt_cosh x).inv (cosh_pos x).ne'
  have e : (cosh)⁻¹ = sech := by funext y; simp [sech]
  rw [e] at h
  convert h using 1
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  have := (cosh_pos x).ne'
  field_simp

theorem kink_second (x : ℝ) : HasDerivAt (fun y => 2 * sech y) (-(2 * (sech x * tanh x))) x := by
  have := (sech_hasDerivAt x).const_mul 2
  convert this using 1; ring

/-- the static sine-Gordon equation `φ'' = sin φ`. -/
theorem kink_sg (x : ℝ) : -(2 * (sech x * tanh x)) = sin (kink x) := by
  have e : kink x = 2 * (kink x / 2) := by ring
  rw [e, Real.sin_two_mul, sin_half_kink, cos_half_kink]; ring

/-- Bogomolny: `½φ'² = 1 − cos φ` for the kink. -/
theorem bps_density (x : ℝ) : (2 * sech x) ^ 2 / 2 = 1 - cos (kink x) := by
  have e : kink x = 2 * (kink x / 2) := by ring
  rw [e, Real.cos_two_mul, cos_half_kink]
  have h := Real.cosh_sq x
  have hc := (cosh_pos x).ne'
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [h]


/-! ### `tanh` limits and the kink energy `8√g` -/

theorem tanh_eq_exp (x : ℝ) : tanh x = 1 - 2 / (exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, exp_neg]
  have h : exp (2 * x) = exp x * exp x := by rw [← exp_add]; ring_nf
  have hp : 0 < exp x := exp_pos x
  rw [h]
  field_simp
  ring

theorem tendsto_tanh_atTop : Filter.Tendsto tanh Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ => exp (2 * x) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (by norm_num)))
  have h2 : Filter.Tendsto (fun x : ℝ => 2 / (exp (2 * x) + 1)) Filter.atTop (nhds 0) :=
    h1.const_div_atTop 2
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  refine h3.congr (fun x => ?_)
  rw [tanh_eq_exp]

theorem tendsto_tanh_atBot : Filter.Tendsto tanh Filter.atBot (nhds (-1)) := by
  have h := tendsto_tanh_atTop.comp Filter.tendsto_neg_atBot_atTop
  have h' := h.neg
  refine h'.congr (fun x => ?_)
  simp [Function.comp, Real.tanh_neg]

theorem tanh_hasDerivAt (x : ℝ) : HasDerivAt tanh (sech x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  have e : (sinh / cosh : ℝ → ℝ) = tanh := by funext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  convert h using 1
  unfold sech
  have := Real.cosh_sq x
  have hc := (cosh_pos x).ne'
  field_simp
  nlinarith [this]

theorem sech_sq_le (y : ℝ) : sech y ^ 2 ≤ 1 / (1 + y ^ 2) := by
  have hsq : y ^ 2 ≤ sinh y ^ 2 := by
    rcases le_total 0 y with h | h
    · have := Real.self_le_sinh_iff.mpr h
      nlinarith
    · have h1 := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [Real.sinh_neg] at h1
      nlinarith
  have hc : 1 + y ^ 2 ≤ cosh y ^ 2 := by
    have := Real.cosh_sq y
    linarith
  unfold sech
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) hc

theorem sech_sq_integrable : MeasureTheory.Integrable (fun y : ℝ => sech y ^ 2) := by
  refine MeasureTheory.Integrable.mono' (g := fun y : ℝ => (1 + y ^ 2)⁻¹) integrable_inv_one_add_sq ?_ ?_
  · have : Continuous (fun y : ℝ => sech y ^ 2) := by
      unfold sech
      exact (continuous_const.div Real.continuous_cosh (fun x => (cosh_pos x).ne')).pow 2
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold sech; positivity)]
    simpa [one_div] using sech_sq_le y

/-- energy density of `φ_g(x) = φ(x/√g)` for the continuum functional `∫ (g/2) φ'² + (1 − cos φ)`. -/
noncomputable def dens (g x : ℝ) : ℝ :=
  g / 2 * (2 * sech (x / √g) / √g) ^ 2 + (1 - cos (kink (x / √g)))

theorem dens_eq (g x : ℝ) (hg : 0 < g) : dens g x = 4 * sech (x / √g) ^ 2 := by
  unfold dens
  have h := bps_density (x / √g)
  have hs : (√g) ^ 2 = g := Real.sq_sqrt hg.le
  have hne : √g ≠ 0 := by positivity
  rw [← h]
  field_simp
  rw [hs]
  ring

/-- the kink rest energy `ε_k = 8√g` (draft §5.1.1). -/
theorem kink_energy_g (g : ℝ) (hg : 0 < g) : ∫ x, dens g x = 8 * √g := by
  have hs : 0 < √g := Real.sqrt_pos.mpr hg
  have hderiv : ∀ x, HasDerivAt (fun y => 4 * √g * tanh (y / √g)) (dens g x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y / √g) (1 / √g) x := (hasDerivAt_id x).div_const _
    have h2 := (tanh_hasDerivAt (x / √g)).comp x h1
    have h3 := h2.const_mul (4 * √g)
    exact h3.congr_deriv (by rw [dens_eq g x hg]; field_simp)
  have hint : MeasureTheory.Integrable (fun x => dens g x) := by
    have : (fun x => dens g x) = fun x => 4 * sech (x / √g) ^ 2 := by funext x; exact dens_eq g x hg
    rw [this]
    have h := (sech_sq_integrable.comp_div hs.ne').const_mul 4
    simpa using h
  have hbot : Filter.Tendsto (fun y : ℝ => 4 * √g * tanh (y / √g)) Filter.atBot (nhds (4 * √g * (-1))) :=
    (tendsto_tanh_atBot.comp (Filter.tendsto_id.atBot_div_const hs)).const_mul _
  have htop : Filter.Tendsto (fun y : ℝ => 4 * √g * tanh (y / √g)) Filter.atTop (nhds (4 * √g * 1)) :=
    (tendsto_tanh_atTop.comp (Filter.tendsto_id.atTop_div_const hs)).const_mul _
  have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [this]; ring

/-! ### Tails and the `sinh⁻²` / `cosh⁻²` interaction forms -/

theorem tail_upper (x : ℝ) : sech x ≤ 2 * exp (-|x|) := by
  unfold sech
  have hc : cosh x = (exp x + exp (-x)) / 2 := Real.cosh_eq x
  have h : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; linarith [exp_pos (-x)]
    · rw [abs_of_nonpos h]; linarith [exp_pos x]
  have e : exp (-|x|) * exp |x| = 1 := by rw [← exp_add]; simp
  have hcosh : exp |x| / 2 ≤ cosh x := by rw [hc]; linarith
  rw [div_le_iff₀ (cosh_pos x)]
  have := mul_le_mul_of_nonneg_left hcosh (exp_pos (-|x|)).le
  nlinarith [this, e]

theorem tail_lower (x : ℝ) : exp (-|x|) ≤ sech x := by
  unfold sech
  have hc : cosh x = (exp x + exp (-x)) / 2 := Real.cosh_eq x
  have h : exp x + exp (-x) ≤ 2 * exp |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      have : exp (-x) ≤ exp x := exp_le_exp.mpr (by linarith)
      linarith
    · rw [abs_of_nonpos h]
      have : exp x ≤ exp (-x) := exp_le_exp.mpr (by linarith)
      linarith
  have hp : 0 < exp |x| := exp_pos _
  rw [exp_neg, hc, le_div_iff₀ (by positivity)]
  have e : (exp |x|)⁻¹ * exp |x| = 1 := inv_mul_cancel₀ hp.ne'
  nlinarith [e]

/-- exact difference of the two interaction profiles: `sinh⁻²x − cosh⁻²x = 4 sinh⁻²(2x)`. -/
theorem sinh_vs_cosh_inv_sq (x : ℝ) (hx : x ≠ 0) :
    1 / sinh x ^ 2 - 1 / cosh x ^ 2 = 4 / sinh (2 * x) ^ 2 := by
  have hs : sinh x ≠ 0 := by
    intro h; exact hx (Real.sinh_eq_zero.mp h)
  have hc := (cosh_pos x).ne'
  rw [Real.sinh_two_mul]
  have := Real.cosh_sq x
  field_simp
  nlinarith [this]

theorem cosh_inv_sq_lt_sinh_inv_sq (x : ℝ) (hx : x ≠ 0) : 1 / cosh x ^ 2 < 1 / sinh x ^ 2 := by
  have h := sinh_vs_cosh_inv_sq x hx
  have hs : sinh (2 * x) ≠ 0 := by
    intro h0; exact hx (by have := Real.sinh_eq_zero.mp h0; linarith)
  have : 0 < 4 / sinh (2 * x) ^ 2 := by positivity
  linarith

/-! ### Breather: the partial differential equation as a polynomial identity -/

/-- residual of the sine-Gordon equation `φ_tt − φ_xx + sin φ` for `φ = 4 arctan u`, from the values `u, u_t, u_tt, u_x, u_xx`. -/
noncomputable def sgResidual (u ut utt ux uxx : ℝ) : ℝ :=
  4 * (utt - uxx) / (1 + u ^ 2) - 8 * u * (ut ^ 2 - ux ^ 2) / (1 + u ^ 2) ^ 2 + sin (4 * arctan u)

theorem sin_four_arctan (u : ℝ) : sin (4 * arctan u) = 4 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
  have e : 4 * arctan u = 2 * (2 * arctan u) := by ring
  rw [e, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hs : (√(1 + u ^ 2)) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hne : √(1 + u ^ 2) ≠ 0 := by positivity
  have h4 : √(1 + u ^ 2) ^ 4 = (1 + u ^ 2) ^ 2 := by
    rw [show √(1 + u ^ 2) ^ 4 = (√(1 + u ^ 2) ^ 2) ^ 2 by ring, hs]
  field_simp
  linear_combination (-4 * u * (1 + u ^ 2) ^ 2) * hs + (-4 * u * (1 - u ^ 2)) * h4

theorem sgResidual_eq (u ut utt ux uxx : ℝ) :
    sgResidual u ut utt ux uxx =
      4 * ((1 + u ^ 2) * (utt - uxx) - 2 * u * (ut ^ 2 - ux ^ 2) + u * (1 - u ^ 2)) / (1 + u ^ 2) ^ 2 := by
  unfold sgResidual
  rw [sin_four_arctan]
  have : (1 + u ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- the breather `u = η sin(ωt) sech(κx)`, `κ² = 1 − ω²`, `η ω = κ`: values of `u` and its derivatives (derivation by `HasDerivAt` below). -/
theorem breather_numerator_zero (s c S T ω κ η : ℝ) (hκ : κ ^ 2 = 1 - ω ^ 2) (hη : η ^ 2 * ω ^ 2 = κ ^ 2)
    (hST : S ^ 2 + T ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) :
    (1 + (η * s * S) ^ 2) * (-(η * ω ^ 2 * s * S) - η * κ ^ 2 * s * S * (T ^ 2 - S ^ 2))
      - 2 * (η * s * S) * ((η * ω * c * S) ^ 2 - (-(η * κ * s * S * T)) ^ 2)
      + (η * s * S) * (1 - (η * s * S) ^ 2) = 0 := by
  linear_combination
    (S * η * s * (S ^ 4 * η ^ 2 * s ^ 2 - S ^ 4 * s ^ 2 + S ^ 2 * T ^ 2 * η ^ 2 * s ^ 2 - S ^ 2 * T ^ 2 * s ^ 2
        - 2 * S ^ 2 * c ^ 2 - S ^ 2 * s ^ 2 + S ^ 2 - T ^ 2)) * hκ
    + (-(S ^ 3 * η * s * (S ^ 2 * s ^ 2 + T ^ 2 * s ^ 2 + 2 * c ^ 2 + s ^ 2))) * hη
    + (S * η * s * (S ^ 2 * η ^ 2 * s ^ 2 + S ^ 2 * s ^ 2 * ω ^ 2 - S ^ 2 * s ^ 2 + 2 * c ^ 2 * ω ^ 2 - 2 * c ^ 2
        + 2 * s ^ 2 * ω ^ 2 - 2 * s ^ 2 - ω ^ 2 + 1)) * hST
    + (-2 * S * η * s * (T - 1) * (T + 1) * (ω - 1) * (ω + 1)) * hsc

/-- consequently the sine-Gordon residual of the breather vanishes (with the derivative values of `u`). -/
theorem breather_residual_zero (s c S T ω κ η : ℝ) (hκ : κ ^ 2 = 1 - ω ^ 2) (hη : η ^ 2 * ω ^ 2 = κ ^ 2)
    (hST : S ^ 2 + T ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) :
    sgResidual (η * s * S) (η * ω * c * S) (-(η * ω ^ 2 * s * S)) (-(η * κ * s * S * T))
      (η * κ ^ 2 * s * S * (T ^ 2 - S ^ 2)) = 0 := by
  rw [sgResidual_eq, breather_numerator_zero s c S T ω κ η hκ hη hST hsc]
  simp

/-- the derivative values used above: `∂ₓ sech(κx) = −κ sech tanh`, `∂ₓ tanh(κx) = κ sech²`. -/
theorem breather_x_derivs (κ x : ℝ) :
    HasDerivAt (fun y => sech (κ * y)) (-(κ * (sech (κ * x) * tanh (κ * x)))) x ∧
    HasDerivAt (fun y => tanh (κ * y)) (κ * sech (κ * x) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => κ * y) κ x := by simpa using (hasDerivAt_id x).const_mul κ
  constructor
  · exact ((sech_hasDerivAt (κ * x)).comp x h1).congr_deriv (by ring)
  · exact ((tanh_hasDerivAt (κ * x)).comp x h1).congr_deriv (by ring)

/-- symmetric breather: the two constituents with slips `+δ`, `−δ` have masses summing to `2 N m₀` (the draft's `δ_slip^{(c)} = 0`). -/
theorem breather_slip_cancel (m0 N δ : ℝ) (hN : |δ| ≤ N) :
    m0 * |N + δ| + m0 * |N - δ| = 2 * N * m0 := by
  have h1 : 0 ≤ N + δ := by linarith [(abs_le.mp hN).1]
  have h2 : 0 ≤ N - δ := by linarith [(abs_le.mp hN).2]
  rw [abs_of_nonneg h1, abs_of_nonneg h2]; ring


/-! ### Kink mass: Braun–Kivshar's convention (retrieved) and the knot→kink charge map -/

/-- Retrieved (Braun & Kivshar, Phys. Rep. 306 (1998), Eqs. (2.31)–(2.34), `iop.kiev.ua/~obraun/myreprints/surveyfk.pdf`, read by agent-reach/Jina):
`m = 2/(π²√g)`, `ε_k = m c² = 8√g`, kink width `δ = a_s √g` with the sound velocity `c = a_s √g` (`ω₀ = 1`).  With the substrate period `a_s = 2π`
the two quoted formulas are the same statement: `m = ε_k / c²`.  The draft's `m_k = 2/(π²√g)` is therefore a unit convention (`a_s = 2π`), not an independent claim. -/
theorem kink_mass_bk (g : ℝ) (hg : 0 < g) : 8 * √g / (2 * π * √g) ^ 2 = 2 / (π ^ 2 * √g) := by
  have hs : (√g) ^ 2 = g := Real.sq_sqrt hg.le
  have hne : √g ≠ 0 := by positivity
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  nlinarith [hs]

/-- converse: `m c² = ε_k` for `m = 2/(π²√g)` and `c = 2π√g`. -/
theorem kink_rest_energy_bk (g : ℝ) (hg : 0 < g) : 2 / (π ^ 2 * √g) * (2 * π * √g) ^ 2 = 8 * √g := by
  have hs : (√g) ^ 2 = g := Real.sq_sqrt hg.le
  have hne : √g ≠ 0 := by positivity
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  nlinarith [hs]

/-- a train of `n` kinks at positions `x j` (each kink rises from `0` to `2π`). -/
noncomputable def kinkTrain (n : ℕ) (x : ℕ → ℝ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range n, kink (y - x j)

theorem kink_tendsto_top : Filter.Tendsto kink Filter.atTop (nhds (2 * π)) := by
  have h := ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp Real.tendsto_exp_atTop).const_mul 4
  have e : (4 : ℝ) * (π / 2) = 2 * π := by ring
  rw [e] at h
  exact h

theorem kink_tendsto_bot : Filter.Tendsto kink Filter.atBot (nhds 0) := by
  have h : Filter.Tendsto (fun y => arctan (exp y)) Filter.atBot (nhds (arctan 0)) :=
    (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
  have h2 := h.const_mul 4
  have e : kink = fun y => 4 * arctan (exp y) := rfl
  rw [e]
  simpa [Real.arctan_zero] using h2

/-- topological charge of the train: the total rise is `2π n`, i.e. winding number `n` (each kink counts `+1`). -/
theorem kinkTrain_charge (n : ℕ) (x : ℕ → ℝ) :
    Filter.Tendsto (kinkTrain n x) Filter.atTop (nhds (2 * π * n)) ∧
    Filter.Tendsto (kinkTrain n x) Filter.atBot (nhds 0) := by
  constructor
  · have h : ∀ j ∈ Finset.range n, Filter.Tendsto (fun y => kink (y - x j)) Filter.atTop (nhds (2 * π)) :=
      fun j _ => kink_tendsto_top.comp (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
    have := tendsto_finsetSum (Finset.range n) h
    have e : kinkTrain n x = fun y => ∑ j ∈ Finset.range n, kink (y - x j) := rfl
    rw [e]
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using this
  · have h : ∀ j ∈ Finset.range n, Filter.Tendsto (fun y => kink (y - x j)) Filter.atBot (nhds 0) :=
      fun j _ => kink_tendsto_bot.comp (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)
    have := tendsto_finsetSum (Finset.range n) h
    have e : kinkTrain n x = fun y => ∑ j ∈ Finset.range n, kink (y - x j) := rfl
    rw [e]
    simpa using this

end YMEP.FK
