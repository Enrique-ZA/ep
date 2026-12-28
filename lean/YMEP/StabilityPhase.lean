import YMEP.HeavyCandidates
import YMEP.TrigEnclosure
import YMEP.AlphaParams
import YMEP.MeshIntegers
import Mathlib.RingTheory.RootsOfUnity.Complex
import YMEP.PNBridge
import YMEP.BreitWigner
import YMEP.OperatorStructures

/-!
# YMEP.StabilityPhase — D4/D5: the action-level inputs for odd-`N` stability and for the phase order `10`
-/

namespace YMEP.StabPhase

open Real

/-! ### D4: exchange phase around a ring -/

/-- the cost `1 − cos(θ·(N−1))` of the loop of one particle around a ring with `N − 1` others, exchange phase `θ`. -/
noncomputable def ringCost (θ : ℝ) (N : ℕ) : ℝ := 1 - cos (θ * ((N : ℝ) - 1))

theorem ringPhase_fermion (N : ℕ) : ∏ _i ∈ Finset.range N, (-1 : ℤ) = (-1) ^ N := by
  simp [Finset.prod_const]

theorem ringCost_nonneg (θ : ℝ) (N : ℕ) : 0 ≤ ringCost θ N := by
  unfold ringCost; linarith [Real.cos_le_one (θ * ((N : ℝ) - 1))]

theorem ringCost_zero (N : ℕ) : ringCost 0 N = 0 := by simp [ringCost]

/-- fermions (`θ = π`), `N = m + 1`: the cost is `1 − (−1)^m`. -/
theorem ringCost_pi_succ (m : ℕ) : ringCost π (m + 1) = 1 - (-1) ^ m := by
  unfold ringCost
  have : π * (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) * π := by push_cast; ring
  rw [this, Real.cos_nat_mul_pi]

theorem ringCost_pi_zero_iff (N : ℕ) (hN : 1 ≤ N) : ringCost π N = 0 ↔ N % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [ringCost_pi_succ, sub_eq_zero, eq_comm, neg_one_pow_eq_one_iff_even (by norm_num), Nat.even_iff]
  omega

/-- fermions: even `N` costs `2`, odd `N` costs `0`. -/
theorem ringCost_pi_values (m : ℕ) : (m % 2 = 0 → ringCost π (m + 1) = 0) ∧ (m % 2 = 1 → ringCost π (m + 1) = 2) := by
  rw [ringCost_pi_succ]
  constructor
  · intro h; rw [(Nat.even_iff.mpr h).neg_one_pow]; norm_num
  · intro h; rw [(Nat.odd_iff.mpr h).neg_one_pow]; norm_num

/-- the same cost written as the mesh sector cost with reference phase `z₀ = −1`: `1 − Re(z₀⁻¹ (−1)^n) = 1 + (−1)^n`. -/
theorem ringCost_pi_eq (N : ℕ) (hN : 1 ≤ N) : ringCost π N = 1 + (-1) ^ N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [ringCost_pi_succ, pow_succ]; ring

/-! ### D5: the phase order is the number of sites per cell -/

noncomputable def zeta (q : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / q)

theorem zeta_primitive (q : ℕ) (hq : q ≠ 0) : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q hq

/-- `ζ_{2m}^m = −1`: the first LOCKED odd `N` is `q/2`. -/
theorem locked_first (m : ℕ) (hm : m ≠ 0) : zeta (2 * m) ^ m = -1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have : (m : ℂ) * (2 * π * Complex.I / ((2 * m : ℕ) : ℂ)) = π * Complex.I := by
    push_cast
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    field_simp
  rw [this, Complex.exp_pi_mul_I]

theorem lattice_side_ten : YMEP.MeshInt.meshReadouts.conf1 = 10 ∧
    YMEP.MeshInt.meshReadouts.conf1 ^ YMEP.MeshInt.meshReadouts.spatial = YMEP.MeshInt.meshReadouts.volume :=
  ⟨rfl, YMEP.MeshInt.volume_is_power⟩

/-! ### the up quark as the first LOCKED knot, `N = q/2` -/

/-- `(2/π) arctan 2 ∈ (0.7048, 0.7049)`. -/
theorem two_over_pi_arctan_two : 0.7048 < (2 / π) * arctan 2 ∧ (2 / π) * arctan 2 < 0.7049 := by
  obtain ⟨a1, a2⟩ := YMEP.Trig.arctan_half_enc
  have h : arctan 2 = π / 2 - arctan (1 / 2) := by
    have := Real.arctan_inv_of_pos (x := 1 / 2) (by norm_num)
    norm_num at this
    linarith
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < π := Real.pi_pos
  have e : (2 / π) * arctan 2 = 1 - (2 / π) * arctan (1 / 2) := by
    rw [h]; field_simp
  rw [e]
  have k1 : (2 / π) * arctan (1 / 2) < 0.2952 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; nlinarith
  have k2 : 0.2951 < (2 / π) * arctan (1 / 2) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; nlinarith
  constructor <;> linarith

/-- mass of the first LOCKED knot `N = q/2` with `N_c = q`: `m₀ (q/2 + δ_PN(q/2; q))`. -/
noncomputable def upMass (q : ℕ) : ℝ :=
  YMEP.BR.m0S * ((q : ℝ) / 2 + YMEP.AlphaParams.deltaPN YMEP.AlphaParams.alpha q ((q : ℝ) / 2))

theorem upMass_formula (q : ℕ) (hq : 0 < q) :
    upMass q = YMEP.BR.m0S * ((q : ℝ) / 2 - (2 / π) * arctan 2 * (1 + YMEP.AlphaParams.alpha * (q + π))) := by
  unfold upMass YMEP.AlphaParams.deltaPN
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (q : ℝ) / ((q : ℝ) / 2) = 2 := by field_simp
  rw [this]; ring

theorem upMass_inner (q : ℕ) (hq : 0 < q) (_hq2 : q ≤ 20) :
    (q : ℝ) / 2 - 0.7049 * (1 + 0.0072974 * (q + 3.1416)) <
        (q : ℝ) / 2 - (2 / π) * arctan 2 * (1 + YMEP.AlphaParams.alpha * (q + π)) ∧
    (q : ℝ) / 2 - (2 / π) * arctan 2 * (1 + YMEP.AlphaParams.alpha * (q + π)) <
        (q : ℝ) / 2 - 0.7048 * (1 + 0.0072973 * (q + 3.1415)) := by
  obtain ⟨a1, a2⟩ := two_over_pi_arctan_two
  obtain ⟨b1, b2⟩ := YMEP.AlphaParams.alpha_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hB1 : 1 + 0.0072973 * (q + 3.1415) < 1 + YMEP.AlphaParams.alpha * (q + π) := by
    have : 0.0072973 * (q + 3.1415) < YMEP.AlphaParams.alpha * (q + π) :=
      mul_lt_mul'' b1 (by linarith) (by norm_num) (by positivity)
    linarith
  have hB2 : 1 + YMEP.AlphaParams.alpha * (q + π) < 1 + 0.0072974 * (q + 3.1416) := by
    have : YMEP.AlphaParams.alpha * (q + π) < 0.0072974 * (q + 3.1416) :=
      mul_lt_mul'' b2 (by linarith) (by linarith [Real.pi_pos]) (by positivity)
    linarith
  have hlo := mul_lt_mul'' a1 hB1 (by norm_num) (by positivity)
  have hhi := mul_lt_mul'' a2 hB2 (by linarith [Real.pi_pos]) (by positivity)
  constructor <;> linarith

theorem upMass_bounds (q : ℕ) (h6 : 6 ≤ q) (hq2 : q ≤ 20) :
    0.5104265 * ((q : ℝ) / 2 - 0.7049 * (1 + 0.0072974 * (q + 3.1416))) < upMass q ∧
    upMass q < 0.5104267 * ((q : ℝ) / 2 - 0.7048 * (1 + 0.0072973 * (q + 3.1415))) := by
  obtain ⟨m1, m2⟩ := YMEP.Heavy.m0S_range
  have hq : 0 < q := by omega
  obtain ⟨i1, i2⟩ := upMass_inner q hq hq2
  rw [upMass_formula q hq]
  have hq6 : (6 : ℝ) ≤ q := by exact_mod_cast h6
  have hIlo : 0 ≤ (q : ℝ) / 2 - 0.7049 * (1 + 0.0072974 * (q + 3.1416)) := by nlinarith
  have hin : 0 ≤ (q : ℝ) / 2 - (2 / π) * arctan 2 * (1 + YMEP.AlphaParams.alpha * (q + π)) := by linarith
  have hm : 0 ≤ YMEP.BR.m0S := by linarith
  constructor
  · exact mul_lt_mul'' m1 i1 (by norm_num) hIlo
  · exact mul_lt_mul'' m2 i2 hm hin

theorem upMass_ten : 2.157 < upMass 10 ∧ upMass 10 < 2.158 := by
  obtain ⟨h1, h2⟩ := upMass_bounds 10 (by norm_num) (by norm_num)
  constructor <;> norm_num at h1 h2 <;> linarith

theorem upMass_six : 0.9 < |upMass 6 - 2.16| := by
  obtain ⟨h1, h2⟩ := upMass_bounds 6 (by norm_num) (by norm_num)
  norm_num at h1 h2
  rw [lt_abs]; right; linarith

theorem upMass_fourteen : 0.9 < |upMass 14 - 2.16| := by
  obtain ⟨h1, h2⟩ := upMass_bounds 14 (by norm_num) (by norm_num)
  norm_num at h1 h2
  rw [lt_abs]; left; linarith

theorem upMass_eighteen : 0.9 < |upMass 18 - 2.16| := by
  obtain ⟨h1, h2⟩ := upMass_bounds 18 (by norm_num) (by norm_num)
  norm_num at h1 h2
  rw [lt_abs]; left; linarith

/-! ### D4, intrinsic form: the reference phase is the holonomy of the unit-charge sector (reduced Burau eigenvalue `−t` at `t = 1`)
-/

/-- closed-braid holonomy `(−t)^N` at `t = 1`. -/
noncomputable def holN (N : ℕ) : ℂ := (-1 : ℂ) ^ N

theorem hol_one : holN 1 = -1 := by simp [holN]

theorem holN_re (N : ℕ) : (holN N).re = (-1 : ℝ) ^ N := by
  have : holN N = (((-1 : ℝ) ^ N : ℝ) : ℂ) := by unfold holN; push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- sector cost relative to the unit charge. -/
noncomputable def burauCost (N : ℕ) : ℝ := 1 - ((holN 1)⁻¹ * holN N).re

theorem burauCost_eq (N : ℕ) : burauCost N = 1 + (-1 : ℝ) ^ N := by
  unfold burauCost
  have : (holN 1)⁻¹ * holN N = -(holN N) := by rw [hol_one]; simp
  rw [this, Complex.neg_re, holN_re]; ring

theorem burauCost_zero_iff (N : ℕ) : burauCost N = 0 ↔ N % 2 = 1 := by
  rw [burauCost_eq]
  constructor
  · intro h
    rcases Nat.even_or_odd N with he | ho
    · rw [he.neg_one_pow] at h; norm_num at h
    · exact Nat.odd_iff.mp ho
  · intro h
    rw [(Nat.odd_iff.mpr h).neg_one_pow]; norm_num

theorem burauCost_eq_ring (N : ℕ) (hN : 1 ≤ N) : burauCost N = ringCost π N := by
  rw [burauCost_eq, ringCost_pi_eq N hN]

/-- centre order `q`: the holonomy of charge `N` equals the unit-charge holonomy iff `q ∣ N − 1`. -/
theorem compat_zeta (q : ℕ) (hq : q ≠ 0) (N : ℕ) (hN : 1 ≤ N) : zeta q ^ N = zeta q ^ 1 ↔ q ∣ N - 1 := by
  have hz := zeta_primitive q hq
  have hne : zeta q ≠ 0 := hz.ne_zero hq
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [pow_one, pow_succ, show m + 1 - 1 = m by omega]
  constructor
  · intro h
    have : zeta q ^ m = 1 := by
      have := mul_right_cancel₀ hne (h.trans (one_mul _).symm)
      exact this
    exact hz.dvd_of_pow_eq_one m this
  · intro h
    rw [(hz.pow_eq_one_iff_dvd m).mpr h, one_mul]

/-! ### D5: the single integer `10` -/

theorem bloch_phases (z : ℂ) : z ^ 10 = 1 ↔ ∃ m < 10, z = zeta 10 ^ m := by
  constructor
  · intro h
    obtain ⟨m, hm, e⟩ := (zeta_primitive 10 (by norm_num)).eq_pow_of_pow_eq_one h
    exact ⟨m, hm, e.symm⟩
  · rintro ⟨m, _, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, (zeta_primitive 10 (by norm_num)).pow_eq_one, one_pow]

/-- four data-free counts give `10`: the symmetric-unitary parameters of a 4-valent crossing, the conformal-group dimension of `R³`, the unit-width vertex strength, the lattice side;
the Bloch phases of a ring of that many sites are the tenth roots of unity (`bloch_phases`). -/
theorem phase_order_ten :
    YMEP.PNBridge.symUnitaryDim 4 = 10 ∧ YMEP.PNBridge.symUnitaryDim (3 + 1) = (YMEP.M0.conformalDim 3 : ℚ) ∧
    YMEP.BW.vertexStrength = 10 ∧ YMEP.MeshInt.meshReadouts.conf1 = 10 ∧ IsPrimitiveRoot (zeta 10) 10 :=
  ⟨YMEP.PNBridge.crossing_vertex_params, (YMEP.PNBridge.Nc_from_crossing).2, YMEP.BW.vertexStrength_eq_Nc, rfl,
    zeta_primitive 10 (by norm_num)⟩

/-! ### D5, the link between holonomy and Bloch phase -/

theorem weyl_det {n : ℕ} {ω : ℂ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : A * B = ω • (B * A)) : ω ^ n = 1 := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at h1
  have hne : A.det * B.det ≠ 0 := mul_ne_zero hA hB
  have h2 : A.det * B.det = ω ^ n * (A.det * B.det) := by
    calc A.det * B.det = ω ^ n * (B.det * A.det) := h1
      _ = ω ^ n * (A.det * B.det) := by rw [mul_comm B.det A.det]
  have h3 : (1 : ℂ) * (A.det * B.det) = ω ^ n * (A.det * B.det) := by rw [one_mul]; exact h2
  exact (mul_right_cancel₀ hne h3).symm

theorem order_dvd_cell {n q : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω q) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (h : A * B = ω • (B * A)) : q ∣ n :=
  hω.dvd_of_pow_eq_one n (weyl_det A B hA hB h)

/-- the LOCKED/FREE classification is non-trivial and `Δ_N(ζ_q)` is defined. -/
def NonDegenerate (q : ℕ) : Prop :=
  zeta q ≠ -1 ∧ (∃ N : ℕ, N % 2 = 1 ∧ zeta q ^ N = -1) ∧ (∃ N : ℕ, N % 2 = 1 ∧ zeta q ^ N ≠ -1)

theorem zeta_one : zeta 1 = 1 := by
  unfold zeta; simp [Complex.exp_two_pi_mul_I]

theorem zeta_two : zeta 2 = -1 := by
  unfold zeta
  have : (2 * π * Complex.I / ((2 : ℕ) : ℂ)) = π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem nondegenerate_ten : NonDegenerate 10 := by
  have hp := zeta_primitive 10 (by norm_num)
  have h5 : zeta 10 ^ 5 = -1 := by simpa using locked_first 5 (by norm_num)
  have hne : zeta 10 ≠ -1 := by
    intro h
    have h2 : zeta 10 ^ 2 = 1 := by rw [h]; norm_num
    have := hp.dvd_of_pow_eq_one 2 h2
    omega
  exact ⟨hne, ⟨5, by norm_num, h5⟩, ⟨1, by norm_num, by simpa using hne⟩⟩

theorem not_nondegenerate_one : ¬ NonDegenerate 1 := by
  rintro ⟨_, ⟨N, _, h⟩, _⟩
  rw [zeta_one, one_pow] at h
  norm_num at h

theorem not_nondegenerate_two : ¬ NonDegenerate 2 := by
  rintro ⟨h, _, _⟩
  exact h zeta_two

theorem not_nondegenerate_five : ¬ NonDegenerate 5 := by
  rintro ⟨_, ⟨N, _, h⟩, _⟩
  have hp := (zeta_primitive 5 (by norm_num)).pow_eq_one
  have : (zeta 5 ^ N) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [h] at this
  norm_num at this

/-- among the divisors of the cell size `10`, only `q = 10` is non-degenerate. -/
theorem nondegenerate_only_ten (q : ℕ) (hq : q ∣ 10) (h : NonDegenerate q) : q = 10 := by
  have hd : q ∈ Nat.divisors 10 := by simp [hq]
  have : Nat.divisors 10 = {1, 2, 5, 10} := by decide
  rw [this] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact absurd h not_nondegenerate_one
  · exact absurd h not_nondegenerate_two
  · exact absurd h not_nondegenerate_five
  · rfl

/-- two covariant translations on a cell of `conf1 = 10` sites that commute up to a holonomy phase `ω` of order `q`, with a non-degenerate LOCKED/FREE classification, force `q = 10`. -/
theorem holonomy_fixes_order {q : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω q) (_hz : ω = zeta q)
    (A B : Matrix (Fin YMEP.MeshInt.meshReadouts.conf1) (Fin YMEP.MeshInt.meshReadouts.conf1) ℂ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (h : A * B = ω • (B * A)) (hnd : NonDegenerate q) : q = 10 := by
  have hdvd := order_dvd_cell hω A B hA hB h
  have : YMEP.MeshInt.meshReadouts.conf1 = 10 := rfl
  rw [this] at hdvd
  exact nondegenerate_only_ten q hdvd hnd

end YMEP.StabPhase
