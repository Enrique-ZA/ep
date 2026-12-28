import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YMEP.AlphaParams
import YMEP.ModelSelection

/-!
# YMEP.M0FirstPrinciples — `particle_phys13.py` … `particle_phys17.py`

* v13: `m₀ = (Lk·N_c^d/dim SO(6))·M*_Pl·α^D·[1 + α cos²(π/N_c)(1 + α(1−D))]`, `D = 11`, `N_c = 10`,
  `dim SO(6) = 15`, `Lk = 1`, `N_c^d = 10³`.
* v14–v16: `alexander_polynomial(N,t) = (t^N+1)/(t+1)`; `knot_stability`: even `N` unstable, odd `N`
  locked iff `|Δ_N(ζ)| < 1e-10` with `ζ = e^{2πi/N_c}`.
* v17: `D = dim S³ + 1 + dim S⁷`, `N_c = conformal_dim(3)`, `dim SO(6) = conformal_dim(4)`,
  `conformal_dim(n) = (n+1)(n+2)/2`; BIC-based Bayes factor with `k = 0`, `k_null = n`.

Statements proved: `hopf_integers_v17`; `cos_sq_pi_div_ten` (`(5+√5)/8`); `twoLoop_factor_expand`;
`m0_bounds` (`0.5104 < m₀ < 0.5105` for `M*_Pl ∈ (2.4353, 2.4354)·10²¹ MeV`); `zeta_pow_eq_neg_one_iff`
(`ζ^N = −1 ↔ N mod 10 = 5`); `alexander_zero_iff` (`Δ_N(ζ) = 0 ↔ N mod 10 = 5`); `stab_locked_iff`;
`locked_upto_40`; `bf_v17` (`n = 12`, `k = 0`, `k_null = 12`, `χ² = 0.017474`); `bf_phys14_17` (`χ² = 0.206724`).
-/

namespace YMEP.M0

open Real

/-! ## Hopf tower dimensions (v17) -/

def conformalDim (n : ℕ) : ℕ := (n + 1) * (n + 2) / 2

theorem hopf_integers_v17 :
    conformalDim 3 = 10 ∧ conformalDim 4 = 15 ∧ 3 + 1 + 7 = 11 ∧ 10 ^ 3 = 1000 ∧
    conformalDim 7 = 36 := by decide

/-! ## m₀ -/

theorem cos_sq_pi_div_ten : cos (π / 10) ^ 2 = (5 + √5) / 8 := by
  rw [Real.cos_sq (π / 10)]
  have : 2 * (π / 10) = π / 5 := by ring
  rw [this, Real.cos_pi_div_five]
  ring

/-- `m₀ = (Lk·vol/dim)·M*·α^D·[1 + α c (1 + α(1−D))]` with `c = cos²(π/N_c)`. -/
noncomputable def m0Formula (Lk vol dim M α : ℝ) (D : ℕ) (c : ℝ) : ℝ :=
  (Lk * vol / dim) * M * α ^ D * (1 + α * c * (1 + α * (1 - D)))

theorem twoLoop_factor_expand (α D : ℝ) : 1 + α * (1 - D) = 1 + α - α * D := by ring

theorem m0_bounds {M c : ℝ} (hM1 : 2.4353e21 < M) (hM2 : M < 2.4354e21)
    (hc1 : 0.9045 < c) (hc2 : c < 0.9046) :
    0.5104 < m0Formula 1 1000 15 M YMEP.AlphaParams.alpha 11 c ∧
    m0Formula 1 1000 15 M YMEP.AlphaParams.alpha 11 c < 0.5105 := by
  unfold m0Formula YMEP.AlphaParams.alpha
  have ha : (0:ℝ) < 1 / 137.035999084 := by norm_num
  have hb : (0:ℝ) ≤ 1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)) := by norm_num
  constructor
  · have h1 : (0.5104:ℝ) < ((1:ℝ) * 1000 / 15) * 2.4353e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.9045 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) := by
      norm_num
    refine h1.trans_le ?_
    gcongr
  · have h2 : ((1:ℝ) * 1000 / 15) * 2.4354e21 * (1 / 137.035999084) ^ 11 *
        (1 + 1 / 137.035999084 * 0.9046 * (1 + 1 / 137.035999084 * (1 - ((11:ℕ):ℝ)))) < 0.5105 := by
      norm_num
    refine lt_of_le_of_lt ?_ h2
    gcongr

theorem sqrt5_bounds : 2.236 < √5 ∧ √5 < 2.2361 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cos_sq_pi_div_ten_bounds : 0.9045 < cos (π / 10) ^ 2 ∧ cos (π / 10) ^ 2 < 0.9046 := by
  rw [cos_sq_pi_div_ten]
  obtain ⟨a, b⟩ := sqrt5_bounds
  constructor <;> linarith

/-! ## Alexander polynomial at `ζ = e^{2πi/10}` -/

/-- `ζ = exp(2πi/10)`. -/
noncomputable def zeta10 : ℂ := Complex.exp (2 * π * Complex.I / 10)

/-- `Δ_N(t) = (t^N + 1)/(t + 1)`. -/
noncomputable def alexander (N : ℕ) (t : ℂ) : ℂ := (t ^ N + 1) / (t + 1)

theorem zeta10_pow (N : ℕ) : zeta10 ^ N = Complex.exp (N * (2 * π * Complex.I / 10)) := by
  unfold zeta10; rw [← Complex.exp_nat_mul]

theorem zeta_pow_eq_neg_one_iff (N : ℕ) : zeta10 ^ N = -1 ↔ N % 10 = 5 := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [zeta10_pow, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : ((N : ℂ)) = 5 + 10 * (n : ℂ) := by
      have : (N : ℂ) * (2 * π * Complex.I / 10) = π * Complex.I + n * (2 * π * Complex.I) := hn
      have h2 : ((N : ℂ) - 5 - 10 * n) * (π * Complex.I) = 0 := by
        linear_combination 5 * this
      rcases mul_eq_zero.mp h2 with h | h
      · linear_combination h
      · exact absurd h (mul_ne_zero hπ hI)
    have h3 : (N : ℤ) = 5 + 10 * n := by exact_mod_cast h1
    omega
  · intro h
    refine ⟨(N / 10 : ℕ), ?_⟩
    have hN : N = 5 + 10 * (N / 10) := by omega
    have : (N : ℂ) = 5 + 10 * ((N / 10 : ℕ) : ℂ) := by exact_mod_cast hN
    simp only [Int.cast_natCast]
    rw [this]
    ring

theorem zeta10_add_one_ne : zeta10 + 1 ≠ 0 := by
  intro h
  have h1 : zeta10 ^ 1 = -1 := by rw [pow_one]; exact eq_neg_of_add_eq_zero_left h
  have := (zeta_pow_eq_neg_one_iff 1).mp h1
  omega

theorem alexander_zero_iff (N : ℕ) : alexander N zeta10 = 0 ↔ N % 10 = 5 := by
  unfold alexander
  rw [div_eq_zero_iff, or_iff_left zeta10_add_one_ne, ← zeta_pow_eq_neg_one_iff]
  exact add_eq_zero_iff_eq_neg

/-- `knot_stability`. -/
inductive Stab | unstable | locked | free
  deriving DecidableEq, Repr

def stab (N : ℕ) : Stab :=
  if N % 2 = 0 then .unstable else if N % 10 = 5 then .locked else .free

theorem stab_locked_iff (N : ℕ) : stab N = .locked ↔ (N % 2 = 1 ∧ alexander N zeta10 = 0) := by
  rw [alexander_zero_iff]
  unfold stab
  split_ifs <;> simp <;> omega

theorem locked_upto_40 :
    ((List.range 41).filter fun N => stab N = .locked) = [5, 15, 25, 35] := by decide

theorem up_quark_locked : stab 5 = .locked := by decide
theorem tau_free : stab 3481 = .free := by decide
theorem charm_1247_free : stab 1247 = .free := by decide

/-! ## Bayes factor of v17 (`n = 12`, `k = 0`, `k_null = 12`) -/

theorem bf_v17 :
    (2959000 : ℝ) ≤ YMEP.ModelSelection.bf 0.017474 0 12 12 ∧
    YMEP.ModelSelection.bf 0.017474 0 12 12 ≤ 2985984 := by
  rw [YMEP.ModelSelection.bf_formula (by norm_num : (0:ℝ) < 12)]
  have h6 : ((12 : ℝ) - 0) / 2 = (6 : ℕ) := by norm_num
  rw [h6, Real.rpow_natCast]
  have e1 := add_one_le_exp (-0.017474 / 2 : ℝ)
  have e2 : exp (-0.017474 / 2 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  constructor <;> nlinarith

/-- phys14–phys17 print `χ² = 0.206724`, `BF₁₀ = 2.69e6` for the same `n, k, k_null`. -/
theorem bf_phys14_17 :
    (2670000 : ℝ) ≤ YMEP.ModelSelection.bf 0.206724 0 12 12 ∧
    YMEP.ModelSelection.bf 0.206724 0 12 12 ≤ 2710000 := by
  rw [YMEP.ModelSelection.bf_formula (by norm_num : (0:ℝ) < 12)]
  have h6 : ((12 : ℝ) - 0) / 2 = (6 : ℕ) := by norm_num
  rw [h6, Real.rpow_natCast]
  have e1 := add_one_le_exp (-0.206724 / 2 : ℝ)
  have e2 := add_one_le_exp (0.206724 / 2 : ℝ)
  have e3 : exp (-0.206724 / 2 : ℝ) * exp (0.206724 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hp : 0 < exp (-0.206724 / 2 : ℝ) := exp_pos _
  constructor <;> nlinarith

end YMEP.M0
