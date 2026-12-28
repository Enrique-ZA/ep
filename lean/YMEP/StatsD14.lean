import YMEP.HeavyCandidates
import YMEP.NearestLineML
import YMEP.LeptonCirculant
import YMEP.StabilityPhase
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# YMEP.StatsD14 — D14: selected versus fixed choices, covariance and the null model
-/

namespace YMEP.Stats14

open Real

/-! ### selected versus fixed -/

inductive Row | electron | muon | tau | up | down | strange | charm | bottom | top | W | Z | Higgs | glueball
  deriving DecidableEq

def fixedRows : Finset Row := {Row.electron, Row.muon, Row.tau, Row.up}
def selectedRows : Finset Row := {Row.down, Row.strange, Row.charm, Row.bottom, Row.top, Row.W, Row.Z, Row.Higgs, Row.glueball}

theorem fixed_count : fixedRows.card = 4 := by decide
theorem selected_count : selectedRows.card = 9 := by decide
theorem fixed_selected_partition : (fixedRows ∪ selectedRows).card = 13 ∧ Disjoint fixedRows selectedRows := by decide

/-- the up quark's `N` is `q/2` for the first LOCKED knot, `q = 10`. -/
theorem up_N_fixed : (10 : ℕ) / 2 = 5 ∧ YMEP.StabPhase.zeta 10 ^ 5 = -1 := by
  refine ⟨by norm_num, ?_⟩
  simpa using YMEP.StabPhase.locked_first 5 (by norm_num)

/-! ### covariance: one common-mode error -/

theorem sherman_morrison_chi2 {n : ℕ} (D v r : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    let a := ∑ i, v i * r i / D i
    let b := ∑ i, v i ^ 2 / D i
    let c := a / (1 + b)
    let x : Fin n → ℝ := fun i => (r i - v i * c) / D i
    (∀ i, D i * x i + v i * ∑ j, v j * x j = r i) ∧
      ∑ i, r i * x i = ∑ i, r i ^ 2 / D i - a ^ 2 / (1 + b) := by
  intro a b c x
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hD i).le)
  have h1b : (1 + b) ≠ 0 := by linarith
  have hvx : ∑ j, v j * x j = a - c * b := by
    have : ∀ j, v j * x j = v j * r j / D j - c * (v j ^ 2 / D j) := fun j => by
      simp only [x]; field_simp [(hD j).ne']
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  constructor
  · intro i
    have : D i * x i = r i - v i * c := by simp only [x]; field_simp [(hD i).ne']
    rw [this, hvx]
    have hc : c * (1 + b) = a := by simp only [c]; field_simp
    have : v i * (a - c * b) = v i * c := by
      have : a - c * b = c := by linarith
      rw [this]
    linarith
  · have : ∀ i, r i * x i = r i ^ 2 / D i - c * (v i * r i / D i) := fun i => by
      simp only [x]; field_simp [(hD i).ne']
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc : c * a = a ^ 2 / (1 + b) := by simp only [c]; field_simp
    rw [hc]

theorem chi2_cov_le {n : ℕ} (D v r : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    ∑ i, r i * ((r i - v i * ((∑ j, v j * r j / D j) / (1 + ∑ j, v j ^ 2 / D j))) / D i) ≤ ∑ i, r i ^ 2 / D i := by
  have h := (sherman_morrison_chi2 D v r hD).2
  simp only at h
  rw [h]
  have hb : 0 ≤ ∑ i, v i ^ 2 / D i := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hD i).le)
  have : 0 ≤ (∑ i, v i * r i / D i) ^ 2 / (1 + ∑ i, v i ^ 2 / D i) := by positivity
  linarith

/-! ### null model: the selected-integer Bayes factor is a theta series -/

/-- `1 + 2 Σ_{k ≥ 1} e^{−2π²k²s²} cos(2πky)`. -/
noncomputable def thetaBF (y s : ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, Real.exp (-(2 * π ^ 2 * s ^ 2) * ((k : ℝ) + 1) ^ 2) * cos (2 * π * ((k : ℝ) + 1) * y)

theorem exp_neg_49 : Real.exp (-4.9) < 0.0075 := by
  have h := Real.sum_le_exp_of_nonneg (x := 4.9) (by norm_num) 14
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

theorem thetaBF_dense {s : ℝ} (hs : 1 / 2 ≤ s) (y : ℝ) : |thetaBF y s - 1| ≤ 0.016 := by
  set q := Real.exp (-(2 * π ^ 2 * s ^ 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hpi : 3.14 < π := by have := Real.pi_gt_d2; linarith
  have hexp : -(2 * π ^ 2 * s ^ 2) ≤ -4.9 := by
    have : 4.9 ≤ 2 * π ^ 2 * s ^ 2 := by nlinarith [sq_nonneg (π - 3.14), sq_nonneg (s - 1/2), mul_pos (by norm_num : (0:ℝ) < 3.14) (by norm_num : (0:ℝ) < 3.14)]
    linarith
  have hq1 : q ≤ 0.0075 := le_trans (Real.exp_le_exp.mpr hexp) exp_neg_49.le
  have hqlt : q < 1 := by linarith
  have hterm : ∀ k : ℕ, ‖Real.exp (-(2 * π ^ 2 * s ^ 2) * ((k : ℝ) + 1) ^ 2) * cos (2 * π * ((k : ℝ) + 1) * y)‖ ≤ q ^ (k + 1) := by
    intro k
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hc : |cos (2 * π * ((k : ℝ) + 1) * y)| ≤ 1 := Real.abs_cos_le_one _
    have he : Real.exp (-(2 * π ^ 2 * s ^ 2) * ((k : ℝ) + 1) ^ 2) = q ^ ((k + 1) ^ 2) := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [he]
    have hle : q ^ ((k + 1) ^ 2) ≤ q ^ (k + 1) := by
      apply pow_le_pow_of_le_one hq0 hqlt.le
      nlinarith
    calc q ^ ((k + 1) ^ 2) * |cos (2 * π * ((k : ℝ) + 1) * y)| ≤ q ^ ((k + 1) ^ 2) * 1 := by gcongr
      _ ≤ q ^ (k + 1) := by simpa using hle
  have hsum : HasSum (fun k : ℕ => q ^ (k + 1)) (q / (1 - q)) := by
    have := (hasSum_geometric_of_lt_one hq0 hqlt).mul_left q
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using this
  have hbound := tsum_of_norm_bounded hsum hterm
  unfold thetaBF
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : q / (1 - q) ≤ 0.0076 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have : ‖∑' k : ℕ, Real.exp (-(2 * π ^ 2 * s ^ 2) * ((k : ℝ) + 1) ^ 2) * cos (2 * π * ((k : ℝ) + 1) * y)‖ ≤ 0.0076 :=
    le_trans hbound h2
  rw [Real.norm_eq_abs] at this
  linarith

/-- the dense rows: measurement uncertainty at least half the line spacing (`d ≤ 2 m₀` for odd `N`, `4 m₀` for the breather). -/
theorem dense_rows :
    (1 : ℝ) / 2 ≤ 0.8 / (2 * YMEP.BR.m0S) ∧ (1 : ℝ) / 2 ≤ 4.6 / (4 * YMEP.BR.m0S) ∧ (1 : ℝ) / 2 ≤ 7 / (2 * YMEP.BR.m0S) ∧
    (1 : ℝ) / 2 ≤ 290 / (2 * YMEP.BR.m0S) ∧ (1 : ℝ) / 2 ≤ 13.3 / (2 * YMEP.BR.m0S) ∧ (1 : ℝ) / 2 ≤ 2 / (2 * YMEP.BR.m0S) ∧
    (1 : ℝ) / 2 ≤ 110 / (2 * YMEP.BR.m0S) ∧ (1 : ℝ) / 2 ≤ 30 / (2 * YMEP.BR.m0S) := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  have hm : 0 < YMEP.BR.m0S := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [le_div_iff₀ (by positivity)] <;> nlinarith

section Poisson
open Complex

/-! ### Poisson summation for the line spectrum (from Mathlib's theta functional equation)

`Σ_{m∈ℤ} exp(−π (y − m)²/t) = √t · θ(y, i t)` with `θ(z, τ) = Σ_k exp(2πikz + πik²τ)`; with `t = 2π s²`, `s = σ/d`, the left side is the lattice sum `Σ_N exp(−(x − N d)²/2σ²)` (`y = x/d`) and the
right side is `√(2π) s · (1 + 2Σ_{k≥1} e^{−2π²k²s²} cos 2πky)`, the series `thetaBF`. -/


/-- Poisson summation for the Gaussian: `Σ_m exp(−π (y−m)²/t) = √t · θ(y, i t)`, `t > 0`. -/
theorem poisson_gauss (y t : ℝ) (ht : 0 < t) :
    ∑' m : ℤ, cexp (-(π : ℂ) * ((y : ℂ) - m) ^ 2 / t) = (t : ℂ) ^ (1 / 2 : ℂ) * jacobiTheta₂ (y : ℂ) (I * t) := by
  have hτ : (0 : ℝ) < (I * (t : ℂ)).im := by simpa using ht
  have h := jacobiTheta₂_functional_equation (y : ℂ) (I * t)
  have e1 : (-I * (I * (t : ℂ))) = (t : ℂ) := by
    have : -I * (I * (t : ℂ)) = -(I * I) * t := by ring
    rw [this, I_mul_I]; ring
  rw [e1] at h
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpow : (t : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; intro h; exact ht0 h.1
  have e2 : jacobiTheta₂ ((y : ℂ) / (I * t)) (-1 / (I * t)) =
      ∑' m : ℤ, cexp (2 * π * m * y / t - π * m ^ 2 / t) := by
    unfold jacobiTheta₂ jacobiTheta₂_term
    apply tsum_congr; intro m
    congr 1
    field_simp
    ring_nf
  rw [h, e2]
  have key : (t : ℂ) ^ (1 / 2 : ℂ) * (1 / (t : ℂ) ^ (1 / 2 : ℂ) * cexp (-(π : ℂ) * I * (y : ℂ) ^ 2 / (I * t)) *
      ∑' m : ℤ, cexp (2 * π * m * y / t - π * m ^ 2 / t)) =
      cexp (-(π : ℂ) * I * (y : ℂ) ^ 2 / (I * t)) * ∑' m : ℤ, cexp (2 * π * m * y / t - π * m ^ 2 / t) := by
    field_simp
  rw [key, ← tsum_mul_left]
  apply tsum_congr; intro m
  rw [← Complex.exp_add]
  congr 1
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp
  ring_nf

end Poisson

end YMEP.Stats14
