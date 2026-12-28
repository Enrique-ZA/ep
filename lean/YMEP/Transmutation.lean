import YMEP.HeatKernelBridge

/-!
# YMEP.Transmutation — the area law `m₀ ∝ M α^D` as one-loop dimensional transmutation

Statements proved: `running_pole`, `Lambda_eq_alphaPow_iff`, `b_alpha_product`, `Lambda_eq_wilsonDiag`.
Not derived: the values of `b` and `α_g(M)`.
-/

namespace YMEP.Transmutation

open Real

/-- one-loop running of the inverse coupling. -/
noncomputable def invRun (invAlphaM b M μ : ℝ) : ℝ := invAlphaM - b / (2 * π) * Real.log (M / μ)

/-- the scale at which the one-loop inverse coupling vanishes. -/
noncomputable def Lambda (M b alphaM : ℝ) : ℝ := M * Real.exp (-(2 * π / (b * alphaM)))

theorem running_pole {M b alphaM : ℝ} (hM : 0 < M) (hb : 0 < b) (hα : 0 < alphaM) :
    invRun (1 / alphaM) b M (Lambda M b alphaM) = 0 := by
  unfold invRun Lambda
  have hp : π ≠ 0 := Real.pi_ne_zero
  have e : M / (M * Real.exp (-(2 * π / (b * alphaM)))) = Real.exp (2 * π / (b * alphaM)) := by
    rw [Real.exp_neg]; field_simp
  rw [e, Real.log_exp]
  field_simp
  ring

/-- `Λ = M α^D` iff the exponent `2π/(b α_g)` equals `D ln(1/α)`. -/
theorem Lambda_eq_alphaPow_iff {M b alphaM α : ℝ} (D : ℕ) (hM : 0 < M) (hα : 0 < α) :
    Lambda M b alphaM = M * α ^ D ↔ 2 * π / (b * alphaM) = D * (-Real.log α) := by
  unfold Lambda
  constructor
  · intro h
    have h1 : Real.exp (-(2 * π / (b * alphaM))) = α ^ D := mul_left_cancel₀ hM.ne' h
    have h2 := congrArg Real.log h1
    rw [Real.log_exp, Real.log_pow] at h2
    linarith
  · intro h
    rw [h]
    have : Real.exp (-(↑D * -Real.log α)) = α ^ D := by
      rw [show -((D : ℝ) * -Real.log α) = (D : ℝ) * Real.log α by ring, ← Real.log_pow, Real.exp_log (pow_pos hα D)]
    rw [this]

/-- equivalently `b α_g · D ln(1/α) = 2π`. -/
theorem b_alpha_product {M b alphaM α : ℝ} (D : ℕ) (hM : 0 < M) (hb : 0 < b) (hαM : 0 < alphaM) (hα : 0 < α) :
    Lambda M b alphaM = M * α ^ D ↔ b * alphaM * (D * (-Real.log α)) = 2 * π := by
  rw [Lambda_eq_alphaPow_iff D hM hα]
  have hba : b * alphaM ≠ 0 := by positivity
  rw [div_eq_iff hba]
  constructor <;> intro h <;> linarith

/-- the heat-kernel area law of `HeatKernelBridge` (`wilsonDiag = rc^D`) is this `Λ/M` when `rc C β = α`. -/
theorem Lambda_eq_wilsonDiag {M b alphaM C β : ℝ} (D : ℕ) (_hM : 0 < M)
    (h : 2 * π / (b * alphaM) = D * (C / (2 * β))) :
    Lambda M b alphaM = M * YMEP.HeatKernel.wilsonDiag C β D := by
  unfold Lambda YMEP.HeatKernel.wilsonDiag
  congr 1
  rw [h]
  unfold YMEP.HeatKernel.rc
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end YMEP.Transmutation
