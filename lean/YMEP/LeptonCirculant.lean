import YMEP.TrigEnclosure
import YMEP.LeptonClosure
import YMEP.BallRows
import YMEP.ParticleN

/-!
# YMEP.LeptonCirculant — D11: the lepton integers `N_μ = 207`, `N_τ = 3481` from the `Z₃` circulant spectrum, with no measured mass

Statements proved: `sum_lam`, `sum_sq_lam`, `Q_circulant`, `Q_two_thirds_iff`; `circ_mu`: `(λ_μ/λ_e)²(1 + δ_e) ∈ (206.99, 207.02)`, i.e. `N_μ = 207` (nearest odd integer);
`circ_tau`: `(λ_τ/λ_e)²(1 + δ_e) ∈ (3481.2, 3481.7)` and that minus `δ_τ(3481)` is in `(3481.0, 3481.4)`; no measured lepton mass enters (`δ_e` is the model's, `|δ_e| ∈ (0.0011, 0.00118)` for all `R ∈ [200,210]`).
-/

namespace YMEP.Circ

open Real

/-! ### the `Z₃` circulant spectrum -/

noncomputable def lam0 (a b φ : ℝ) : ℝ := a + 2 * b * cos φ
noncomputable def lam1 (a b φ : ℝ) : ℝ := a + 2 * b * cos (φ + 2 * π / 3)
noncomputable def lam2 (a b φ : ℝ) : ℝ := a + 2 * b * cos (φ + 4 * π / 3)

theorem cos_add_2pi3 (φ : ℝ) : cos (φ + 2 * π / 3) = -cos φ / 2 - √3 / 2 * sin φ := by
  have h1 : 2 * π / 3 = π - π / 3 := by ring
  rw [h1, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem cos_add_4pi3 (φ : ℝ) : cos (φ + 4 * π / 3) = -cos φ / 2 + √3 / 2 * sin φ := by
  have h1 : 4 * π / 3 = π / 3 + π := by ring
  rw [h1, ← add_assoc, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem sum_lam (a b φ : ℝ) : lam0 a b φ + lam1 a b φ + lam2 a b φ = 3 * a := by
  unfold lam0 lam1 lam2
  rw [cos_add_2pi3, cos_add_4pi3]; ring

theorem sum_sq_lam (a b φ : ℝ) : lam0 a b φ ^ 2 + lam1 a b φ ^ 2 + lam2 a b φ ^ 2 = 3 * a ^ 2 + 6 * b ^ 2 := by
  unfold lam0 lam1 lam2
  rw [cos_add_2pi3, cos_add_4pi3]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (6 * b ^ 2) * h + (2 * b ^ 2 * sin φ ^ 2) * h3

/-- `Q = Σλ²/(Σλ)² = 1/3 + 2b²/(3a²)`. -/
theorem Q_circulant {a : ℝ} (ha : a ≠ 0) (b φ : ℝ) :
    (lam0 a b φ ^ 2 + lam1 a b φ ^ 2 + lam2 a b φ ^ 2) / (lam0 a b φ + lam1 a b φ + lam2 a b φ) ^ 2 =
      1 / 3 + 2 * b ^ 2 / (3 * a ^ 2) := by
  rw [sum_lam, sum_sq_lam]
  field_simp
  ring

theorem Q_two_thirds_iff {a : ℝ} (ha : a ≠ 0) (b φ : ℝ) :
    (lam0 a b φ ^ 2 + lam1 a b φ ^ 2 + lam2 a b φ ^ 2) / (lam0 a b φ + lam1 a b φ + lam2 a b φ) ^ 2 = 2 / 3 ↔
      b ^ 2 = a ^ 2 / 2 := by
  rw [Q_circulant ha]
  have : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    rw [h]; field_simp; ring

/-! ### numerics at `a = 1`, `2b = √2`, `φ = 2/9` -/

theorem cos_two_ninths : 0.975410085 < cos (2 / 9) ∧ cos (2 / 9) < 0.975410086 := by
  have h := YMEP.Trig.cos_taylor (x := 2 / 9) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hp : |YMEP.Trig.cosPoly (2 / 9) - 0.97541008538945| < 1e-12 := by
    rw [abs_lt]; constructor <;> norm_num [YMEP.Trig.cosPoly]
  have ht : (|(2 : ℝ) / 9| ^ 15 * YMEP.Trig.tayK) < 1e-15 := by
    rw [abs_of_pos (by norm_num)]; unfold YMEP.Trig.tayK; norm_num
  rw [abs_le] at h; rw [abs_lt] at hp
  constructor <;> linarith [h.1, h.2, hp.1, hp.2]

theorem sin_two_ninths : 0.220397743 < sin (2 / 9) ∧ sin (2 / 9) < 0.220397744 := by
  have h := YMEP.Trig.sin_taylor (x := 2 / 9) (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hp : |YMEP.Trig.sinPoly (2 / 9) - 0.22039774345612| < 1e-12 := by
    rw [abs_lt]; constructor <;> norm_num [YMEP.Trig.sinPoly]
  have ht : (|(2 : ℝ) / 9| ^ 15 * YMEP.Trig.tayK) < 1e-15 := by
    rw [abs_of_pos (by norm_num)]; unfold YMEP.Trig.tayK; norm_num
  rw [abs_le] at h; rw [abs_lt] at hp
  constructor <;> linarith [h.1, h.2, hp.1, hp.2]

theorem sqrt2_b : 1.41421356 < √2 ∧ √2 < 1.41421357 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt3_b : 1.7320508 < √3 ∧ √3 < 1.73205081 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- the three eigenvalues at `a = 1`, `2b = √2`, `φ = 2/9`. -/
noncomputable def lamE : ℝ := 1 + √2 * (-cos (2 / 9) / 2 - √3 / 2 * sin (2 / 9))
noncomputable def lamM : ℝ := 1 + √2 * (-cos (2 / 9) / 2 + √3 / 2 * sin (2 / 9))
noncomputable def lamT : ℝ := 1 + √2 * cos (2 / 9)

/-- product of two positive intervals. -/
theorem mulb {x y x1 x2 y1 y2 : ℝ} (hx1 : x1 < x) (hx2 : x < x2) (hy1 : y1 < y) (hy2 : y < y2)
    (h0 : 0 ≤ x1) (h0' : 0 ≤ y1) : x1 * y1 < x * y ∧ x * y < x2 * y2 :=
  ⟨mul_lt_mul'' hx1 hy1 h0 h0', mul_lt_mul'' hx2 hy2 (by linarith) (by linarith)⟩

theorem P_b : 0.38174008 < √3 * sin (2 / 9) ∧ √3 * sin (2 / 9) < 0.3817401 := by
  obtain ⟨s1, s2⟩ := sin_two_ninths
  obtain ⟨b1, b2⟩ := sqrt3_b
  obtain ⟨h1, h2⟩ := mulb b1 b2 s1 s2 (by norm_num) (by norm_num)
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem lamE_b : 0.04034988 < lamE ∧ lamE < 0.04034993 := by
  obtain ⟨c1, c2⟩ := cos_two_ninths
  obtain ⟨p1, p2⟩ := P_b
  obtain ⟨a1, a2⟩ := sqrt2_b
  have e : lamE = 1 - √2 * ((cos (2 / 9) + √3 * sin (2 / 9)) / 2) := by unfold lamE; ring
  have v1 : 0.67857508 < (cos (2 / 9) + √3 * sin (2 / 9)) / 2 := by linarith
  have v2 : (cos (2 / 9) + √3 * sin (2 / 9)) / 2 < 0.6785751 := by linarith
  obtain ⟨h1, h2⟩ := mulb a1 a2 v1 v2 (by norm_num) (by norm_num)
  rw [e]; norm_num at h1 h2; constructor <;> linarith

theorem lamM_b : 0.5802119 < lamM ∧ lamM < 0.58021194 := by
  obtain ⟨c1, c2⟩ := cos_two_ninths
  obtain ⟨p1, p2⟩ := P_b
  obtain ⟨a1, a2⟩ := sqrt2_b
  have e : lamM = 1 - √2 * ((cos (2 / 9) - √3 * sin (2 / 9)) / 2) := by unfold lamM; ring
  have v1 : 0.29683499 < (cos (2 / 9) - √3 * sin (2 / 9)) / 2 := by linarith
  have v2 : (cos (2 / 9) - √3 * sin (2 / 9)) / 2 < 0.29683501 := by linarith
  obtain ⟨h1, h2⟩ := mulb a1 a2 v1 v2 (by norm_num) (by norm_num)
  rw [e]; norm_num at h1 h2; constructor <;> linarith

theorem lamT_b : 2.37943816 < lamT ∧ lamT < 2.37943818 := by
  obtain ⟨c1, c2⟩ := cos_two_ninths
  obtain ⟨a1, a2⟩ := sqrt2_b
  obtain ⟨h1, h2⟩ := mulb a1 a2 c1 c2 (by norm_num) (by norm_num)
  unfold lamT; norm_num at h1 h2; constructor <;> linarith

/-- squared eigenvalue ratios. -/
theorem ratio_mu : 206.77 < (lamM / lamE) ^ 2 ∧ (lamM / lamE) ^ 2 < 206.771 := by
  obtain ⟨e1, e2⟩ := lamE_b
  obtain ⟨m1, m2⟩ := lamM_b
  have he : 0 < lamE := by linarith
  have q1 : 14.3795 < lamM / lamE := by rw [lt_div_iff₀ he]; nlinarith
  have q2 : lamM / lamE < 14.37953 := by rw [div_lt_iff₀ he]; nlinarith
  constructor <;> nlinarith

theorem ratio_tau : 3477.46 < (lamT / lamE) ^ 2 ∧ (lamT / lamE) ^ 2 < 3477.48 := by
  obtain ⟨e1, e2⟩ := lamE_b
  obtain ⟨m1, m2⟩ := lamT_b
  have he : 0 < lamE := by linarith
  have q1 : 58.97 < lamT / lamE := by rw [lt_div_iff₀ he]; nlinarith
  have q2 : lamT / lamE < 58.97015 := by rw [div_lt_iff₀ he]; nlinarith
  constructor <;> nlinarith

/-- `N_μ`: `m_μ/m₀ = (λ_μ/λ_e)²(1 + δ_e)` lies in `(206.99, 207.02)`, with no measured lepton mass. -/
theorem circ_mu {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) :
    206.99 < (lamM / lamE) ^ 2 * (1 + YMEP.Lepton.delta R) ∧ (lamM / lamE) ^ 2 * (1 + YMEP.Lepton.delta R) < 207.02 := by
  obtain ⟨d1, d2⟩ := YMEP.Lepton.delta_bounds h1 h2
  obtain ⟨r1, r2⟩ := ratio_mu
  constructor <;> nlinarith

/-- `N_τ`: `N_τ + δ_τ = (λ_τ/λ_e)²(1 + δ_e)`; the target minus the certified `δ_τ(3481)` lies in `(3481.0, 3481.4)`, so the nearest odd integer is `3481`. -/
theorem circ_tau {R : ℝ} (h1 : 200 ≤ R) (h2 : R ≤ 210) :
    3481.2 < (lamT / lamE) ^ 2 * (1 + YMEP.Lepton.delta R) ∧ (lamT / lamE) ^ 2 * (1 + YMEP.Lepton.delta R) < 3481.7 ∧
    3481.0 < (lamT / lamE) ^ 2 * (1 + YMEP.Lepton.delta R) - YMEP.StrandEq.deltaSlipV false 3481 .fermion ∧
    (lamT / lamE) ^ 2 * (1 + YMEP.Lepton.delta R) - YMEP.StrandEq.deltaSlipV false 3481 .fermion < 3481.4 := by
  obtain ⟨d1, d2⟩ := YMEP.Lepton.delta_bounds h1 h2
  obtain ⟨r1, r2⟩ := ratio_tau
  have ht := YMEP.BR.tau_delta
  rw [abs_le] at ht
  push_cast at ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

end YMEP.Circ
