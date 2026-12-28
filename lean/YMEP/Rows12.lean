import YMEP.CovPhysical
import YMEP.StatsD14

/-!
# YMEP.Rows12 — the 12 elementary-particle rows (no glueball): covariance `χ²` and the fixed/selected counts

The glueball is not an elementary particle and is not a row of the paper (author decision 2026-10-31).  The 12 rows are
`(e, μ, τ, u, d, s, c, b, t, W, Z, H)`.

Statements proved: `chi2_box12` (the 12-row analogue of `CovChi2.chi2_box`); `cov_chi2_certified12`: `0.11 ≤ χ²_cov ≤ 0.16` for the 12 certified rows;
`fixed_count12 = 4`, `selected_count12 = 8`, `rows12_card`: the 12 rows are 4 fixed and 8 selected by maximum likelihood.
-/

namespace YMEP.Rows12

open Finset Real YMEP.CovChi2 YMEP.CovPhys YMEP.BR YMEP.StrandEq YMEP.Strand

theorem chi2_box12 (r ρ : Fin 12 → ℝ)
    (hr0 : -0.8323 ≤ r 0 ∧ r 0 ≤ -0.8141) (hρ0 : 8.3 ≤ ρ 0 ∧ ρ 0 ≤ 8.4)
    (hρ1 : 494 ≤ ρ 1) (hl1 : -0.0566 ≤ r 1 / ρ 1 ∧ r 1 / ρ 1 ≤ -0.0555)
    (hR : ∑ i : Fin 10, r i.succ.succ ^ 2 ≤ 0.0052) (hP : ∑ i : Fin 10, ρ i.succ.succ ^ 2 ≤ 0.33) :
    0.11 ≤ chi2 r ρ ∧ chi2 r ρ ≤ 0.16 := by
  have hsplit : ∀ f : Fin 12 → ℝ, ∑ i, f i = f 0 + f 1 + ∑ i : Fin 10, f i.succ.succ := fun f => by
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
    have hrest : 0 ≤ ∑ i : Fin 10, (r i.succ.succ - l * ρ i.succ.succ) ^ 2 :=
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
    have hrestle : ∑ i : Fin 10, (r i.succ.succ - lam * ρ i.succ.succ) ^ 2 ≤
        2 * ∑ i : Fin 10, r i.succ.succ ^ 2 + 2 * lam ^ 2 * ∑ i : Fin 10, ρ i.succ.succ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (r i.succ.succ + lam * ρ i.succ.succ)]
    have hP0 : 0 ≤ ∑ i : Fin 10, ρ i.succ.succ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have : 2 * lam ^ 2 * ∑ i : Fin 10, ρ i.succ.succ ^ 2 ≤ 2 * 0.0033 * 0.33 := by
      apply mul_le_mul (by linarith) hP (by exact hP0) (by norm_num)
    nlinarith

noncomputable def rr12 : Fin 12 → ℝ := ![rr 0, rr 1, rr 2, rr 3, rr 4, rr 5, rr 6, rr 8, rr 9, rr 10, rr 11, rr 12]

noncomputable def ρρ12 : Fin 12 → ℝ := ![ρρ 0, ρρ 1, ρρ 2, ρρ 3, ρρ 4, ρρ 5, ρρ 6, ρρ 8, ρρ 9, ρρ 10, ρρ 11, ρρ 12]

set_option maxHeartbeats 1600000 in
theorem cov_chi2_certified12 : 0.11 ≤ chi2 rr12 ρρ12 ∧ chi2 rr12 ρρ12 ≤ 0.16 := by
  obtain ⟨e1, e2⟩ := r_e_bounds
  obtain ⟨ρe1, ρe2⟩ := rho_e_bounds
  obtain ⟨m1, m2, m3⟩ := muon_row
  apply chi2_box12 rr12 ρρ12
  · exact ⟨e1, e2⟩
  · have h1 := ρe1; have h2 := ρe2; rw [mul_one] at h1 h2
    exact ⟨by show 8.3 ≤ (relQ * m0S * 1) / sD0; linarith, by show (relQ * m0S * 1) / sD0 ≤ 8.4; linarith⟩
  · show 494 ≤ (relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)
    exact m1
  · show -0.0566 ≤ ((massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) /
        ((relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) ∧
      ((massV m0S false 207 .fermion - ((1056583745 / 10 ^ 7 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) /
        ((relQ * m0S * ((207 : ℚ) : ℝ)) / ((24 / 10 ^ 7 : ℚ) : ℝ)) ≤ -0.0555
    obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
    obtain ⟨q1, q2⟩ := relQ_bounds
    have hv : 0 < relQ * m0S * ((207 : ℚ) : ℝ) := by
      have : (0 : ℝ) < relQ := by linarith
      have : 0 < m0S := by linarith
      positivity
    have hu : ((24 / 10 ^ 7 : ℚ) : ℝ) ≠ 0 := by norm_num
    rw [div_div_div_cancel_right₀ hu]
    exact ⟨m2, m3⟩
  · have hsum : ∑ i : Fin 10, rr12 i.succ.succ ^ 2 =
        rr 2 ^ 2 + rr 3 ^ 2 + rr 4 ^ 2 + rr 5 ^ 2 + rr 6 ^ 2 + rr 8 ^ 2 + rr 9 ^ 2 + rr 10 ^ 2 +
          rr 11 ^ 2 + rr 12 ^ 2 := by
      simp [Fin.sum_univ_succ, rr12]; ring_nf
    rw [hsum]
    have h2 : rr 2 ^ 2 ≤ 0.0115 ^ 2 * (1 + 0.2219 ^ 2) := row_tau.1
    have h3 : rr 3 ^ 2 ≤ 0.0305 ^ 2 * (1 + 0.0005 ^ 2) := row_u.1
    have h4 : rr 4 ^ 2 ≤ 0.0455 ^ 2 * (1 + 0.0008 ^ 2) := row_d.1
    have h5 : rr 5 ^ 2 ≤ 0.0215 ^ 2 * (1 + 0.0014 ^ 2) := row_s.1
    have h6 : rr 6 ^ 2 ≤ 0.0015 ^ 2 * (1 + 0.0032 ^ 2) := row_c.1
    have h8 : rr 8 ^ 2 ≤ 0.0215 ^ 2 * (1 + 0.0068 ^ 2) := row_b.1
    have h9 : rr 9 ^ 2 ≤ 0.0025 ^ 2 * (1 + 0.0067 ^ 2) := row_t.1
    have h10 : rr 10 ^ 2 ≤ 0.0265 ^ 2 * (1 + 0.068 ^ 2) := row_W.1
    have h11 : rr 11 ^ 2 ≤ 0.0045 ^ 2 * (1 + 0.5124 ^ 2) := row_Z.1
    have h12 : rr 12 ^ 2 ≤ 0.0035 ^ 2 * (1 + 0.0128 ^ 2) := row_H.1
    norm_num at h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 ⊢
    linarith
  · have hsum : ∑ i : Fin 10, ρρ12 i.succ.succ ^ 2 =
        ρρ 2 ^ 2 + ρρ 3 ^ 2 + ρρ 4 ^ 2 + ρρ 5 ^ 2 + ρρ 6 ^ 2 + ρρ 8 ^ 2 + ρρ 9 ^ 2 + ρρ 10 ^ 2 +
          ρρ 11 ^ 2 + ρρ 12 ^ 2 := by
      simp [Fin.sum_univ_succ, ρρ12]; ring_nf
    rw [hsum]
    have h2 : ρρ 2 ^ 2 ≤ 0.2219 ^ 2 := row_tau.2
    have h3 : ρρ 3 ^ 2 ≤ 0.0005 ^ 2 := row_u.2
    have h4 : ρρ 4 ^ 2 ≤ 0.0008 ^ 2 := row_d.2
    have h5 : ρρ 5 ^ 2 ≤ 0.0014 ^ 2 := row_s.2
    have h6 : ρρ 6 ^ 2 ≤ 0.0032 ^ 2 := row_c.2
    have h8 : ρρ 8 ^ 2 ≤ 0.0068 ^ 2 := row_b.2
    have h9 : ρρ 9 ^ 2 ≤ 0.0067 ^ 2 := row_t.2
    have h10 : ρρ 10 ^ 2 ≤ 0.068 ^ 2 := row_W.2
    have h11 : ρρ 11 ^ 2 ≤ 0.5124 ^ 2 := row_Z.2
    have h12 : ρρ 12 ^ 2 ≤ 0.0128 ^ 2 := row_H.2
    norm_num at h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 ⊢
    linarith

/-! ### fixed versus selected, 12 rows -/

open YMEP.Stats14

def rows12 : Finset Row := (fixedRows ∪ selectedRows).erase Row.glueball

def selectedRows12 : Finset Row := selectedRows.erase Row.glueball

theorem fixed_count12 : fixedRows.card = 4 := fixed_count

theorem selected_count12 : selectedRows12.card = 8 := by decide

theorem rows12_card : rows12.card = 12 ∧ rows12 = fixedRows ∪ selectedRows12 ∧ Disjoint fixedRows selectedRows12 := by decide

end YMEP.Rows12
