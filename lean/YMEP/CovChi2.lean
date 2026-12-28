import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# YMEP.CovChi2 — the common-mode covariance `χ²` as a profile over one nuisance parameter (D14, abstract part)
-/

namespace YMEP.CovChi2

open Finset

variable {n : ℕ}

noncomputable def chi2 (r ρ : Fin n → ℝ) : ℝ :=
  ∑ i, r i ^ 2 - (∑ i, ρ i * r i) ^ 2 / (1 + ∑ i, ρ i ^ 2)

noncomputable def Fp (r ρ : Fin n → ℝ) (l : ℝ) : ℝ := ∑ i, (r i - l * ρ i) ^ 2 + l ^ 2

theorem Fp_eq (r ρ : Fin n → ℝ) (l : ℝ) :
    Fp r ρ l = chi2 r ρ + (1 + ∑ i, ρ i ^ 2) * (l - (∑ i, ρ i * r i) / (1 + ∑ i, ρ i ^ 2)) ^ 2 := by
  have hb : 0 ≤ ∑ i, ρ i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h1b : (1 + ∑ i, ρ i ^ 2) ≠ 0 := by linarith
  unfold Fp chi2
  have e : ∑ i, (r i - l * ρ i) ^ 2 = ∑ i, r i ^ 2 - 2 * l * ∑ i, ρ i * r i + l ^ 2 * ∑ i, ρ i ^ 2 := by
    have : ∀ i, (r i - l * ρ i) ^ 2 = r i ^ 2 - 2 * l * (ρ i * r i) + l ^ 2 * ρ i ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e]
  field_simp
  ring

theorem chi2_le_Fp (r ρ : Fin n → ℝ) (l : ℝ) : chi2 r ρ ≤ Fp r ρ l := by
  rw [Fp_eq]
  have hb : 0 ≤ ∑ i, ρ i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have : 0 ≤ (1 + ∑ i, ρ i ^ 2) * (l - (∑ i, ρ i * r i) / (1 + ∑ i, ρ i ^ 2)) ^ 2 := by positivity
  linarith

theorem chi2_eq_Fp_opt (r ρ : Fin n → ℝ) :
    chi2 r ρ = Fp r ρ ((∑ i, ρ i * r i) / (1 + ∑ i, ρ i ^ 2)) := by
  rw [Fp_eq]; ring

theorem lower_of_forall (r ρ : Fin n → ℝ) {L : ℝ} (h : ∀ l, L ≤ Fp r ρ l) : L ≤ chi2 r ρ := by
  rw [chi2_eq_Fp_opt]; exact h _

/-- the 13-row bound: row `0` (electron) and row `1` (muon) as intervals, the other eleven rows aggregated. -/
theorem chi2_box (r ρ : Fin 13 → ℝ)
    (hr0 : -0.8323 ≤ r 0 ∧ r 0 ≤ -0.8141) (hρ0 : 8.3 ≤ ρ 0 ∧ ρ 0 ≤ 8.4)
    (hρ1 : 494 ≤ ρ 1) (hl1 : -0.0566 ≤ r 1 / ρ 1 ∧ r 1 / ρ 1 ≤ -0.0555)
    (hR : ∑ i : Fin 11, r i.succ.succ ^ 2 ≤ 0.0052) (hP : ∑ i : Fin 11, ρ i.succ.succ ^ 2 ≤ 0.33) :
    0.11 ≤ chi2 r ρ ∧ chi2 r ρ ≤ 0.16 := by
  have hsplit : ∀ f : Fin 13 → ℝ, ∑ i, f i = f 0 + f 1 + ∑ i : Fin 11, f i.succ.succ := fun f => by
    simp [Fin.sum_univ_succ]; ring
  have hρ1pos : 0 < ρ 1 := by linarith
  set lam := r 1 / ρ 1 with hlam
  have hr1 : r 1 = lam * ρ 1 := by rw [hlam]; field_simp
  constructor
  · -- lower bound
    apply lower_of_forall
    intro l
    unfold Fp
    rw [hsplit (fun i => (r i - l * ρ i) ^ 2)]
    have hrest : 0 ≤ ∑ i : Fin 11, (r i.succ.succ - l * ρ i.succ.succ) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    by_cases hw : |l - lam| < 7e-4
    · rw [abs_lt] at hw
      have hl : -0.0573 ≤ l ∧ l ≤ -0.0548 := by constructor <;> linarith [hw.1, hw.2, hl1.1, hl1.2]
      have hm : -l * ρ 0 ≤ 0.0573 * 8.4 :=
        mul_le_mul (by linarith [hl.1]) hρ0.2 (by linarith [hρ0.1]) (by norm_num)
      have hneg : r 0 - l * ρ 0 ≤ -0.3327 := by nlinarith [hr0.2]
      have e0 : 0.1106 ≤ (r 0 - l * ρ 0) ^ 2 := by nlinarith
      have e1 : 0.003 ≤ l ^ 2 := by nlinarith [hl.1, hl.2]
      have : 0 ≤ (r 1 - l * ρ 1) ^ 2 := sq_nonneg _
      linarith
    · have hw' : 7e-4 ≤ |l - lam| := not_lt.mp hw
      have e1 : (r 1 - l * ρ 1) ^ 2 = ρ 1 ^ 2 * (l - lam) ^ 2 := by rw [hr1]; ring
      have h2 : (7e-4) ^ 2 ≤ (l - lam) ^ 2 := by
        rw [← sq_abs (l - lam)]; exact pow_le_pow_left₀ (by norm_num) hw' 2
      have h3 : 494 ^ 2 ≤ ρ 1 ^ 2 := pow_le_pow_left₀ (by norm_num) hρ1 2
      have h4 : 494 ^ 2 * (7e-4) ^ 2 ≤ ρ 1 ^ 2 * (l - lam) ^ 2 := mul_le_mul h3 h2 (by positivity) (by positivity)
      have e0 : 0 ≤ (r 0 - l * ρ 0) ^ 2 := sq_nonneg _
      have el : 0 ≤ l ^ 2 := sq_nonneg _
      rw [e1]
      norm_num at h4
      linarith
  · -- upper bound: F at l = lam
    have h := chi2_le_Fp r ρ lam
    refine le_trans h ?_
    unfold Fp
    rw [hsplit (fun i => (r i - lam * ρ i) ^ 2)]
    have t1 : r 1 - lam * ρ 1 = 0 := by rw [hr1]; ring
    rw [t1]
    have hlam2 : lam ^ 2 ≤ 0.0033 := by nlinarith [hl1.1, hl1.2]
    have e0 : (r 0 - lam * ρ 0) ^ 2 ≤ 0.1382 := by
      have m1 : 0.0555 * 8.3 ≤ -lam * ρ 0 :=
        mul_le_mul (by linarith [hl1.2]) hρ0.1 (by norm_num) (by linarith [hl1.1])
      have m2 : -lam * ρ 0 ≤ 0.0566 * 8.4 :=
        mul_le_mul (by linarith [hl1.1]) hρ0.2 (by linarith [hρ0.1]) (by norm_num)
      have hlo : -0.3717 ≤ r 0 - lam * ρ 0 := by linarith [hr0.1]
      have hhi : r 0 - lam * ρ 0 ≤ -0.3386 := by linarith [hr0.2]
      nlinarith
    have hrestle : ∑ i : Fin 11, (r i.succ.succ - lam * ρ i.succ.succ) ^ 2 ≤
        2 * ∑ i : Fin 11, r i.succ.succ ^ 2 + 2 * lam ^ 2 * ∑ i : Fin 11, ρ i.succ.succ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (r i.succ.succ + lam * ρ i.succ.succ)]
    have hP0 : 0 ≤ ∑ i : Fin 11, ρ i.succ.succ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have : 2 * lam ^ 2 * ∑ i : Fin 11, ρ i.succ.succ ^ 2 ≤ 2 * 0.0033 * 0.33 := by
      apply mul_le_mul (by linarith) hP (by exact hP0) (by norm_num)
    nlinarith

end YMEP.CovChi2
