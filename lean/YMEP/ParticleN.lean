import YMEP.GhostSpectrum
import YMEP.PlanckConvention
import YMEP.V2Checks

/-!
# YMEP.ParticleN — D11: the particle-specific integers `N` (muon `207`, tau `3481`, charm `1247`, the ghost list)
-/

namespace YMEP.ParticleN

open Real

/-! ### the muon integer -/

theorem muon_integral :
    (206.9999 < YMEP.PlanckConv.mu / YMEP.BR.m0S ∧ YMEP.PlanckConv.mu / YMEP.BR.m0S < 207.0002) ∧
    ∀ k : ℤ, k ≠ 207 → 0.99 < |YMEP.PlanckConv.mu / YMEP.BR.m0S - k| := by
  obtain ⟨r1, r2⟩ := YMEP.PlanckConv.ratio_eight_pi
  refine ⟨⟨r1, r2⟩, fun k hk => ?_⟩
  by_cases h : k ≤ 206
  · have : (k : ℝ) ≤ 206 := by exact_mod_cast h
    rw [lt_abs]; left; linarith
  · have : (208 : ℝ) ≤ k := by exact_mod_cast (by omega : (208 : ℤ) ≤ k)
    rw [lt_abs]; right; linarith

/-! ### Koide's invariant on the lepton integers -/

/-- `Q(a,b,c) = (a² + b² + c²)/(a + b + c)²`. -/
noncomputable def koideQ (a b c : ℝ) : ℝ := (a ^ 2 + b ^ 2 + c ^ 2) / (a + b + c) ^ 2

theorem koide_solution {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b) :
    koideQ a b (2 * (a + b) + √(3 * (a ^ 2 + b ^ 2) + 12 * a * b)) = 2 / 3 := by
  set r := √(3 * (a ^ 2 + b ^ 2) + 12 * a * b) with hr
  have hr2 : r ^ 2 = 3 * (a ^ 2 + b ^ 2) + 12 * a * b := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  unfold koideQ
  have hd : (a + b + (2 * (a + b) + r)) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hd]
  nlinarith [hr2]

theorem sqrt207_bounds : 14.38749456 < √207 ∧ √207 < 14.38749457 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- the Koide solution for the electron (`a = 1`) and muon (`b = √207`) knots is `x² ≈ 3481`. -/
theorem koide_tau :
    3480.995 < (2 * (1 + √207) + √(3 * (1 ^ 2 + (√207) ^ 2) + 12 * 1 * √207)) ^ 2 ∧
    (2 * (1 + √207) + √(3 * (1 ^ 2 + (√207) ^ 2) + 12 * 1 * √207)) ^ 2 < 3480.998 := by
  obtain ⟨b1, b2⟩ := sqrt207_bounds
  have h207 : (√207) ^ 2 = 207 := Real.sq_sqrt (by norm_num)
  rw [h207]
  have hr1 : 28.22498 < √(3 * (1 ^ 2 + 207) + 12 * 1 * √207) := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith
  have hr2 : √(3 * (1 ^ 2 + 207) + 12 * 1 * √207) < 28.22499 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  constructor <;> nlinarith

theorem koide_integers : |koideQ 1 (√207) 59 - 2 / 3| < 2e-7 := by
  obtain ⟨b1, b2⟩ := sqrt207_bounds
  unfold koideQ
  have hp : 0 < (1 + √207 + 59) ^ 2 := by positivity
  have h207 : (√207) ^ 2 = 207 := Real.sq_sqrt (by norm_num)
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; nlinarith

/-! ### the charm integer -/

/-- the odd `N` whose breather line `2N·m₀` is nearest to `1273.0` MeV is `1247`; all other odd `N` are more than `2` MeV away. -/
theorem charm_nearest :
    |2 * (1247 : ℝ) * YMEP.BR.m0S - 1273.0| < 0.01 ∧
    ∀ n : ℕ, n % 2 = 1 → n ≠ 1247 → 2 < |2 * (n : ℝ) * YMEP.BR.m0S - 1273.0| := by
  have h := YMEP.V2Checks.m0S_tight
  rw [abs_le] at h
  push_cast at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun n hn hne => ?_⟩
  · rw [abs_lt]; constructor <;> nlinarith
  · by_cases hl : n ≤ 1245
    · have : (n : ℝ) ≤ 1245 := by exact_mod_cast hl
      rw [lt_abs]; right; nlinarith
    · have hg : 1249 ≤ n := by omega
      have : (1249 : ℝ) ≤ n := by exact_mod_cast hg
      rw [lt_abs]; left; nlinarith

/-! ### the ghost rule -/

/-- "odd `N < 90` not occupied by a Standard Model particle". -/
def ghostRule : Finset ℕ := (Finset.range 90).filter (fun n => n % 2 = 1 ∧ n ∉ YMEP.Ghost.occupied)

theorem ghostRule_card : ghostRule.card = 42 := by decide

theorem fifteen_mem_ghostRule : 15 ∈ ghostRule := by decide

theorem ghostList_eq_rule_erase : YMEP.Tpcm.ghostList.toFinset = ghostRule.erase 15 := by decide

/-- `15` and the retained `25` are both multiples of `5` (Alexander class LOCKED); `25` is on the printed list, `15` is not. -/
theorem locked_same_class : 15 % 5 = 0 ∧ 25 % 5 = 0 ∧ 25 ∈ YMEP.Tpcm.ghostList ∧ 15 ∉ YMEP.Tpcm.ghostList := by decide

/-- charges of Pauli composites of the occupied light knots `{1, 5, 9}`. -/
def pauliSums : Finset ℕ := (({1, 5, 9} : Finset ℕ).powerset).image (fun t => t.sum id)

theorem pauliSums_odd : (pauliSums.filter (fun n => n % 2 = 1)) = {1, 5, 9, 15} := by decide

/-- the printed ghost list is exactly the odd `N < 90` that are not Pauli composites of `{1, 5, 9}`. -/
theorem ghostList_eq_pauli_rule :
    YMEP.Tpcm.ghostList.toFinset = (Finset.range 90).filter (fun n => n % 2 = 1 ∧ n ∉ pauliSums) := by decide

/-- `15 = 1 + 5 + 9`. -/
theorem fifteen_composite : (15 : ℕ) = 1 + 5 + 9 ∧ 15 ∈ pauliSums := by decide

end YMEP.ParticleN
