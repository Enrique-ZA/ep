import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YMEP.StrandEquation
import YMEP.M0Numerics
import YMEP.CrystalParamsNumerics
import YMEP.M0FirstPrinciples

/-!
# YMEP.PNBridge `δ_PN`: the form `arctan(N_c/N)` and the multiplier `1 + α(N_c + π)`

`δ_PN(N) = −(2/π) arctan(N_c/N) · (1 + α(N_c + π))`.

Statements proved: `ring_delta_identity`, `ring_delta_solution`, `winding_slip`, `beta_ring`, `deltaPN_eq_ringSlip`,
`ringSlip_pos_of_repulsive`, `deltaPN_eq_attractive_ringSlip`;
`sommerfeld_series_check`, `sommerfeld_first_order`, `mult_product_first_order`, `mult_product_gap_lt`, `bernoulli_vertices`,
`schwinger_vertex_multiplier_bounds`; `crossings_per_unit_linking`, `unit_linking_two_vertices` (`m = 2`); `multiplier_effect_lt_sigmaN_up`;
`deltaPN_half_at_Nc`, `strong_pinning_iff`, `nu_coefficient`, `mult_vs_nu_gap`;
`symUnitaryDim_eq`, `crossing_vertex_params`, `sym4_entries`, `symUnitary_eq_conformal`, `Nc_from_crossing`.
-/

namespace YMEP.PNBridge

open Real

/-! ## ring (Kronig–Penney, `q = 0`) with delta scatterers -/

/-- `1 − cos x − β sin x = 2 sin(x/2)(sin(x/2) − β cos(x/2))`. -/
theorem ring_delta_identity (x β : ℝ) :
    1 - cos x - β * sin x = 2 * sin (x / 2) * (sin (x / 2) - β * cos (x / 2)) := by
  have h1 : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq (x / 2)
    have h2 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
      have := Real.cos_sq (x / 2)
      have e : 2 * (x / 2) = x := by ring
      rw [e] at this; linarith
    nlinarith [hs]
  have h3 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    have := Real.sin_two_mul (x / 2)
    have e : 2 * (x / 2) = x := by ring
    rwa [e] at this
  rw [h1, h3]; ring

/-- the nontrivial branch `x = 2π n + 2 arctan β` solves the periodic condition `cos x + β sin x = 1`. -/
theorem ring_delta_solution (β : ℝ) (n : ℤ) :
    cos (2 * π * n + 2 * arctan β) + β * sin (2 * π * n + 2 * arctan β) = 1 := by
  set θ := arctan β with hθ
  have hc : cos θ ≠ 0 := (Real.cos_arctan_pos β).ne'
  have hs : sin θ = β * cos θ := by
    have := Real.tan_arctan β
    rw [Real.tan_eq_sin_div_cos] at this
    field_simp at this; linarith
  have e1 : (2 * π * n + 2 * θ) / 2 = θ + n * π := by ring
  have key := ring_delta_identity (2 * π * n + 2 * θ) β
  rw [e1] at key
  have : sin (θ + n * π) - β * cos (θ + n * π) = 0 := by
    rw [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
    have : (-1:ℝ) ^ n * sin θ - β * ((-1) ^ n * cos θ) = (-1) ^ n * (sin θ - β * cos θ) := by ring
    rw [this, hs]; simp
  rw [this] at key
  linarith

/-- winding quantum number with `m` equal scatterers: `d = m n + (m/π) arctan β`, i.e. the slip `(m/π) arctan β`. -/
noncomputable def ringSlip (m β : ℝ) : ℝ := (m / π) * arctan β

/-- the quantization condition in the variable `x = 2π d/m` holds at `d = m n + ringSlip m β`. -/
theorem winding_slip {m : ℝ} (hm : 0 < m) (β : ℝ) (n : ℤ) :
    cos (2 * π * (m * n + ringSlip m β) / m) + β * sin (2 * π * (m * n + ringSlip m β) / m) = 1 := by
  have e : 2 * π * (m * n + ringSlip m β) / m = 2 * π * n + 2 * arctan β := by
    unfold ringSlip; field_simp
  rw [e]; exact ring_delta_solution β n

/-- ring wavenumber `k = 2πN/L` turns `β = m λ/(ħ² k)` into `N_c / N` with `N_c = m λ L/(2π ħ²)`. -/
theorem beta_ring {mass lam hbar L N : ℝ} (hh : hbar ≠ 0) (hN : N ≠ 0) (hL : L ≠ 0) :
    mass * lam / (hbar ^ 2 * (2 * π * N / L)) = (mass * lam * L / (2 * π * hbar ^ 2)) / N := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp

/-- `δ_PN` is minus the multiplier times the `m = 2` ring slip at `β = N_c/N`. The minus sign is the
attractive (δ-well) branch; see `ringSlip_pos_of_repulsive` and `deltaPN_eq_attractive_ringSlip`. -/
theorem deltaPN_eq_ringSlip (α n N : ℝ) (_hN : N ≠ 0) :
    YMEP.AlphaParams.deltaPN α n N = -(1 + α * (n + π)) * ringSlip 2 (n / N) := by
  unfold YMEP.AlphaParams.deltaPN ringSlip
  ring

/-- A repulsive scatterer (`β > 0`) shifts the winding quantum number upward: the ring slip is positive. -/
theorem ringSlip_pos_of_repulsive {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) : 0 < ringSlip m β := by
  unfold ringSlip
  have h1 : 0 < arctan β := by rw [← arctan_zero]; exact arctan_strictMono hβ
  exact mul_pos (div_pos hm pi_pos) h1

/-- `δ_PN` is the multiplier times the `m = 2` ring slip at the attractive (δ-well) value `β = −N_c/N`. -/
theorem deltaPN_eq_attractive_ringSlip (α n N : ℝ) :
    YMEP.AlphaParams.deltaPN α n N = (1 + α * (n + π)) * ringSlip 2 (-(n / N)) := by
  unfold YMEP.AlphaParams.deltaPN ringSlip
  rw [arctan_neg]
  ring

/-! ## the multiplier as the first order of a product of independent factors -/

/-- Sommerfeld–Gamow–Sakharov factor series (retrieved: `T = 1 + η/2 + η²/12 + …`): the coefficients make `T·(1 − e^{−η}) = η` to order `η⁴`. -/
theorem sommerfeld_series_check (η : ℝ) :
    (1 + η / 2 + η ^ 2 / 12) * (η - η ^ 2 / 2 + η ^ 3 / 6 - η ^ 4 / 24) =
      η - η ^ 5 / 144 - η ^ 6 / 288 := by
  ring

/-- `η = 2πα/v` ⇒ first-order term `πα/v`; at `v = 1` it is `πα`. -/
theorem sommerfeld_first_order (α v : ℝ) : 1 + (2 * π * α / v) / 2 = 1 + π * α / v := by
  ring

/-- `(1 + πα)(1 + N_c α) = 1 + α(N_c + π) + π N_c α²`. -/
theorem mult_product_first_order (α n : ℝ) :
    (1 + π * α) * (1 + n * α) = (1 + α * (n + π)) + π * n * α ^ 2 := by
  ring

/-- the neglected cross term for `α = 1/137.035999084`, `N_c = 10` is below `0.0017`. -/
theorem mult_product_gap_lt : π * 10 * YMEP.AlphaParams.alpha ^ 2 < 0.0017 := by
  have p := pi_lt_d6
  unfold YMEP.AlphaParams.alpha
  nlinarith [pi_pos]

/-- Bernoulli: `N_c` independent per-vertex factors `(1 + c α)` have first order `N_c c α` and are bounded by `e^{N_c c α}`. -/
theorem bernoulli_vertices {x : ℝ} (hx : -1 ≤ x) (n : ℕ) :
    1 + n * x ≤ (1 + x) ^ n ∧ (1 + x) ^ n ≤ exp (n * x) := by
  constructor
  · exact one_add_mul_le_pow (by linarith) n
  · have h := Real.add_one_le_exp x
    have h0 : 0 ≤ 1 + x := by linarith
    calc (1 + x) ^ n ≤ (exp x) ^ n := by gcongr; linarith
      _ = exp (n * x) := by rw [← Real.exp_nat_mul]

/-- with the Schwinger per-vertex coefficient `c = 1/(2π)` (retrieved) the multiplier `1 + α(N_c c + π)` is `(1.0345, 1.0346)`,
    versus `1 + α(N_c + π) ∈ (1.0958, 1.0960)` for `c = 1`. -/
theorem schwinger_vertex_multiplier_bounds :
    (1.0345 : ℝ) < 1 + YMEP.AlphaParams.alpha * (10 / (2 * π) + π) ∧
    1 + YMEP.AlphaParams.alpha * (10 / (2 * π) + π) < 1.0346 ∧
    (1.0958 : ℝ) < 1 + YMEP.AlphaParams.alpha * (10 + π) ∧
    1 + YMEP.AlphaParams.alpha * (10 + π) < 1.0960 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hp := pi_pos
  unfold YMEP.AlphaParams.alpha
  have h1 : (10 : ℝ) / (2 * π) < 10 / (2 * 3.141592) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity); linarith
  have h2 : (10 : ℝ) / (2 * 3.141593) < 10 / (2 * π) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity); linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## `m = 2`: crossing vertices per unit linking number (retrieved definition)

Retrieved (web, 2026-10-30; linking-number definition used in torus-link references, e.g. arXiv:2212.12463 and the `T(2,n)` crossing-number
statement `c(T(2,n)) = n`): `Lk = (Σ crossing signs)/2`. For the closure of `σ^N` (all crossings of one sign) there are `N` crossings and
`Lk = N/2`, i.e. **two crossing vertices per unit of linking number**; the minimal linked configuration `Lk = 1` has `m = 2` vertices on its cycle. -/

/-- sum of the crossing signs of the closure of `σ^N` (all `+1`). -/
def signSum (N : ℕ) : ℤ := (List.replicate N (1 : ℤ)).sum

theorem signSum_eq (N : ℕ) : signSum N = N := by simp [signSum]

/-- linking number `Lk = (Σ signs)/2` (as a rational). -/
def linkingNumber (N : ℕ) : ℚ := (signSum N : ℚ) / 2

theorem crossings_per_unit_linking (N : ℕ) : (N : ℚ) = 2 * linkingNumber N := by
  unfold linkingNumber; rw [signSum_eq]; push_cast; ring

/-- `Lk = 1` ⇔ two crossing vertices. -/
theorem unit_linking_two_vertices (N : ℕ) : linkingNumber N = 1 ↔ N = 2 := by
  unfold linkingNumber; rw [signSum_eq]
  constructor
  · intro h; have : (N : ℚ) = 2 := by push_cast at h; linarith
    exact_mod_cast this
  · rintro rfl; norm_num

/-! ## How much does the open per-vertex coefficient matter? (quantified, up quark)

The multiplier changes `δ_PN(N=5)` by `α(N_c + π)·(2/π) arctan 2 < α(N_c + π) < 0.0959`, while the up-quark width in `N`-units is
`σ/m₀ = 0.07/m₀ > 0.1371`. So the coefficient `c` of the vertex term is below the resolution of the only LOCKED fermion. -/

theorem multiplier_effect_lt_sigmaN_up :
    |YMEP.AlphaParams.deltaPN YMEP.AlphaParams.alpha 10 5
        - (-(2 / π) * arctan (10 / 5))| < 0.07 / YMEP.M0.m0Formula 1 1000 15 YMEP.V2Constants.mPlStarMeV
          YMEP.AlphaParams.alpha 11 (cos (π / 10) ^ 2) := by
  obtain ⟨m1, m2⟩ := YMEP.M0Num.m0_bounds_constants
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have ha := YMEP.AlphaParams.alpha_bounds
  have hatan : 0 < arctan (10 / 5 : ℝ) := arctan_pos.mpr (by norm_num)
  have hlt : arctan (10 / 5 : ℝ) < π / 2 := arctan_lt_pi_div_two _
  have e : YMEP.AlphaParams.deltaPN YMEP.AlphaParams.alpha 10 5
        - (-(2 / π) * arctan (10 / 5))
        = -(2 / π) * arctan (10 / 5) * (YMEP.AlphaParams.alpha * (10 + π)) := by
    unfold YMEP.AlphaParams.deltaPN; ring
  rw [e]
  have hp : (0:ℝ) < 2 / π := by positivity
  have hq : (2 / π) * arctan (10 / 5 : ℝ) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one pi_pos]; linarith
  have hA : YMEP.AlphaParams.alpha * (10 + π) < 0.0959 := by
    obtain ⟨a1, a2⟩ := ha
    nlinarith
  have hApos : 0 < YMEP.AlphaParams.alpha * (10 + π) := by
    have : 0 < YMEP.AlphaParams.alpha := by linarith [ha.1]
    positivity
  have habs : |-(2 / π) * arctan (10 / 5 : ℝ) * (YMEP.AlphaParams.alpha * (10 + π))|
      = ((2 / π) * arctan (10 / 5 : ℝ)) * (YMEP.AlphaParams.alpha * (10 + π)) := by
    rw [neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]
  rw [habs]
  have hlt1 : ((2 / π) * arctan (10 / 5 : ℝ)) * (YMEP.AlphaParams.alpha * (10 + π))
      < 1 * 0.0959 := by
    apply mul_lt_mul'' hq hA (by positivity) hApos.le
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-! ## Does `N_c` close as the coupling? (Lean test)

In the ring model `N_c = κ/2` and `β = N_c/N`. Tests:
1. `β = 1` exactly at `N = N_c`, where `arctan β = π/4`: the slip is **half** of its saturation `(1 + α(N_c+π))` there (`deltaPN_half_at_Nc`);
2. the dispatch rule of the strand equation (strong pinning for `N ≤ N_c`) is *exactly* `β ≥ 1` ⇔ `|δ_PN| ≥ half-saturation` (`strong_pinning_iff`),
   so the same `N_c` that fixes the arctan argument fixes the regime boundary — no second parameter;
3. the `N_c α` term of the multiplier equals the model's own vertex strain `ν = N_c ξ` up to `N_c α² π cos²(π/N_c)` (`nu_coefficient`),
   and the multiplier with `ν` in place of `N_c α` differs from the draft's by `< 0.0016` (`mult_vs_nu_gap`). -/

/-- at `N = N_c` the argument is `1`, the slip is half-saturated. -/
theorem deltaPN_half_at_Nc (α n : ℝ) (hn : 0 < n) :
    YMEP.AlphaParams.deltaPN α n n = -(1 + α * (n + π)) / 2 := by
  unfold YMEP.AlphaParams.deltaPN
  rw [div_self hn.ne', Real.arctan_one]
  field_simp
  ring

/-- the strong-pinning boundary `N ≤ N_c` is exactly `|δ_PN| ≥ ½(1 + α(N_c+π))`. -/
theorem strong_pinning_iff {α n N : ℝ} (hα : 0 < α) (hn : 0 < n) (hN : 0 < N) :
    N ≤ n ↔ (1 + α * (n + π)) / 2 ≤ -YMEP.AlphaParams.deltaPN α n N := by
  have hm : 0 < 1 + α * (n + π) := by positivity
  have e : -YMEP.AlphaParams.deltaPN α n N = (1 + α * (n + π)) * ((2 / π) * arctan (n / N)) := by
    unfold YMEP.AlphaParams.deltaPN; ring
  rw [e]
  constructor
  · intro h
    have h1 : 1 ≤ n / N := by rw [le_div_iff₀ hN]; linarith
    have h2 : π / 4 ≤ arctan (n / N) := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1
    have h3 : 1 / 2 ≤ (2 / π) * arctan (n / N) := by
      have : (2 / π) * (π / 4) = 1 / 2 := by field_simp; ring
      calc 1 / 2 = (2 / π) * (π / 4) := this.symm
        _ ≤ (2 / π) * arctan (n / N) := by gcongr
    nlinarith
  · intro h
    by_contra hc
    have hc := not_le.mp hc
    have h1 : n / N < 1 := by rw [div_lt_one hN]; exact hc
    have h2 : arctan (n / N) < π / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono h1
    have h3 : (2 / π) * arctan (n / N) < 1 / 2 := by
      have : (2 / π) * (π / 4) = 1 / 2 := by field_simp; ring
      calc (2 / π) * arctan (n / N) < (2 / π) * (π / 4) := by gcongr
        _ = 1 / 2 := this
    nlinarith

/-- exact: `α N_c − N_c ξ = N_c α² π cos²(π/10)` with `ξ = α(1 − απ cos²(π/10))`. -/
theorem nu_coefficient (α n : ℝ) :
    α * n - n * (α * (1 - α * π * cos (π / 10) ^ 2)) = n * α ^ 2 * π * cos (π / 10) ^ 2 := by
  ring

theorem mult_vs_nu_gap :
    |(1 + YMEP.AlphaParams.alpha * (10 + π)) - (1 + 10 * YMEP.Lepton.xiB + π * YMEP.AlphaParams.alpha)| < 0.0016 := by
  obtain ⟨x1, x2⟩ := YMEP.Crystal.xi_val
  have p := pi_lt_d6
  have ha := YMEP.AlphaParams.alpha_bounds
  unfold YMEP.AlphaParams.alpha at *
  rw [abs_lt]
  constructor <;> nlinarith [pi_pos]

/-- real dimension of symmetric unitary `n × n` matrices: `dim U(n) − dim O(n)`. -/
def symUnitaryDim (n : ℕ) : ℚ := (n : ℚ) ^ 2 - n * (n - 1) / 2

theorem symUnitaryDim_eq (n : ℕ) : symUnitaryDim n = n * (n + 1) / 2 := by
  unfold symUnitaryDim; ring

/-- a crossing is a 4-valent vertex: its time-reversal-invariant scattering matrix has `10` real parameters. -/
theorem crossing_vertex_params : symUnitaryDim 4 = 10 := by
  unfold symUnitaryDim; norm_num

/-- independent entries of a symmetric `4 × 4` matrix: `6` off-diagonal + `4` diagonal. -/
theorem sym4_entries : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≤ p.2)).card = 10 := by
  decide

theorem sym4_split : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2)).card = 6 := by
  decide

/-- the symmetric-unitary count at valency `d + 1` is the conformal-algebra dimension in `d` dimensions. -/
theorem symUnitary_eq_conformal (d : ℕ) :
    symUnitaryDim (d + 1) = (YMEP.M0.conformalDim d : ℚ) := by
  rw [symUnitaryDim_eq]
  unfold YMEP.M0.conformalDim
  have h2 : 2 ∣ (d + 1) * (d + 2) := by
    have := Nat.even_mul_succ_self (d + 1)
    exact even_iff_two_dvd.mp this
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast; ring

/-- `N_c`: valency `4 = 3 + 1` (4-regular crossing graph; `3` = proved mesh span dimension) gives `10 = conformalDim 3`. -/
theorem Nc_from_crossing : symUnitaryDim (3 + 1) = 10 ∧ symUnitaryDim (3 + 1) = (YMEP.M0.conformalDim 3 : ℚ) := by
  refine ⟨crossing_vertex_params, ?_⟩
  exact symUnitary_eq_conformal 3

end YMEP.PNBridge
