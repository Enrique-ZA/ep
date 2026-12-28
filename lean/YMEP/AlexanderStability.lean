import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import YMEP.M0FirstPrinciples

/-!
# YMEP.AlexanderStability — component count of `(2,N)` torus links; sign and `|N| = 1` conventions for `Δ_N`

Statements proved: `components_eq_gcd` (for every `N : ℤ`, the number of cycles of `swap^N` equals `gcd(2, N)`: 2 for even `N`, 1 for odd `N`);
`alexanderZ_neg` (`Δ_{−N}(t) = (t^N)⁻¹ Δ_N(t)`); `alexanderZ_one` (`Δ_{±1} = 1`, away from `t = −1`);
`alexanderZ_zero_iff` (`Δ_N(ζ) = 0 ↔ |N| mod 10 = 5`, all `N : ℤ`); `stabZ_neg`; `stabZ_locked_iff`.
-/

namespace YMEP.AlexanderStab

open YMEP.M0

/-! ## Components of the closure of the 2-strand braid `σ^N` -/

/-- the transposition `σ`. -/
def sig : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem sig_sq : sig ^ 2 = 1 := by
  unfold sig; rw [pow_two, Equiv.swap_mul_self]

/-- the permutation of the closed braid `σ^N`. -/
def braidPerm (N : ℤ) : Equiv.Perm (Fin 2) := sig ^ N

/-- number of cycles of `π`: elements that are the smallest in their `⟨π⟩`-orbit. -/
noncomputable def cycles (π : Equiv.Perm (Fin 2)) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x : Fin 2 => ∀ y : Fin 2, (∃ k : ℤ, (π ^ k) x = y) → x ≤ y).card

theorem braidPerm_even {N : ℤ} (h : 2 ∣ N) : braidPerm N = 1 := by
  obtain ⟨m, rfl⟩ := h
  unfold braidPerm
  rw [zpow_mul]
  have : sig ^ (2 : ℤ) = 1 := by simpa using sig_sq
  rw [this, one_zpow]

theorem braidPerm_odd {N : ℤ} (h : ¬ 2 ∣ N) : braidPerm N = sig := by
  have : N = 2 * (N / 2) + 1 := by omega
  unfold braidPerm
  have h2 : sig ^ (2 : ℤ) = 1 := by simpa using sig_sq
  rw [this, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

theorem cycles_one : cycles 1 = 2 := by
  classical
  unfold cycles
  have : (Finset.univ.filter fun x : Fin 2 => ∀ y : Fin 2, (∃ k : ℤ, ((1 : Equiv.Perm (Fin 2)) ^ k) x = y) → x ≤ y)
      = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rintro y ⟨k, hk⟩
    simp at hk; subst hk; exact le_rfl
  rw [this]; rfl

theorem cycles_sig : cycles sig = 1 := by
  classical
  unfold cycles
  have : (Finset.univ.filter fun x : Fin 2 => ∀ y : Fin 2, (∃ k : ℤ, (sig ^ k) x = y) → x ≤ y) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := h (sig x) ⟨1, by simp⟩
      fin_cases x
      · rfl
      · simp [sig] at this
    · rintro rfl y _
      exact Fin.zero_le _
  rw [this]; rfl

/-- **components of the closure of `σ^N` equal `gcd(2,N)`** (cycles of `swap^N`). -/
theorem components_eq_gcd (N : ℤ) : cycles (braidPerm N) = Int.gcd 2 N := by
  by_cases h : 2 ∣ N
  · rw [braidPerm_even h, cycles_one]
    obtain ⟨m, rfl⟩ := h
    simp [Int.gcd_mul_right_right]
  · rw [braidPerm_odd h, cycles_sig]
    have : Int.gcd 2 N = 1 := by
      have hc : IsCoprime (2:ℤ) N := ⟨-(N / 2), 1, by omega⟩
      exact Int.isCoprime_iff_gcd_eq_one.mp hc
    rw [this]

/-! ## Alexander polynomial for `N ∈ ℤ` -/

/-- `Δ_N(t) = (t^N + 1)/(t + 1)` for integer `N` (zpow). -/
noncomputable def alexanderZ (N : ℤ) (t : ℂ) : ℂ := (t ^ N + 1) / (t + 1)

theorem alexanderZ_natCast (N : ℕ) (t : ℂ) : alexanderZ (N : ℤ) t = alexander N t := by
  unfold alexanderZ alexander; rw [zpow_natCast]

/-- mirror: `Δ_{−N}(t) = t^{−N} Δ_N(t)` (a Laurent unit times `Δ_N`). -/
theorem alexanderZ_neg {t : ℂ} (ht : t ≠ 0) (N : ℤ) : alexanderZ (-N) t = (t ^ N)⁻¹ * alexanderZ N t := by
  unfold alexanderZ
  rw [zpow_neg]
  have hN : t ^ N ≠ 0 := zpow_ne_zero N ht
  field_simp
  ring

/-- `Δ_{±1} = 1` away from `t = -1`. -/
theorem alexanderZ_one {t : ℂ} (ht : t + 1 ≠ 0) : alexanderZ 1 t = 1 := by
  unfold alexanderZ
  rw [zpow_one, div_self ht]

theorem alexanderZ_neg_one {t : ℂ} (ht0 : t ≠ 0) (ht : t + 1 ≠ 0) : alexanderZ (-1) t = t⁻¹ := by
  rw [alexanderZ_neg ht0, alexanderZ_one ht, zpow_one, mul_one]

theorem zeta10_ne_zero : zeta10 ≠ 0 := by unfold zeta10; exact Complex.exp_ne_zero _

/-- `Δ_N(ζ) = 0 ↔ |N| mod 10 = 5`, every integer `N`. -/
theorem alexanderZ_zero_iff (N : ℤ) : alexanderZ N zeta10 = 0 ↔ N.natAbs % 10 = 5 := by
  rcases Int.eq_nat_or_neg N with ⟨n, rfl | rfl⟩
  · rw [alexanderZ_natCast, alexander_zero_iff]; simp
  · rw [alexanderZ_neg zeta10_ne_zero, alexanderZ_natCast, mul_eq_zero, alexander_zero_iff]
    simp [zeta10_ne_zero]

/-- stability for integer `N` via `|N|`. -/
def stabZ (N : ℤ) : Stab := stab N.natAbs

theorem stabZ_neg (N : ℤ) : stabZ (-N) = stabZ N := by
  unfold stabZ; rw [Int.natAbs_neg]

theorem stabZ_locked_iff (N : ℤ) : stabZ N = .locked ↔ (N.natAbs % 2 = 1 ∧ alexanderZ N zeta10 = 0) := by
  rw [alexanderZ_zero_iff]
  unfold stabZ
  rw [stab_locked_iff, alexander_zero_iff]

end YMEP.AlexanderStab
