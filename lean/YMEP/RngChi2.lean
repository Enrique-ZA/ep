import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# YMEP.RngChi2 — random number generator and `chi2_sf` of `particles.c` / `particles_scan.c`

C code: xorshift64* (`rng_next`), uniform `(next >> 11)·2⁻⁵³`, Box–Muller `rng_gauss`
(caches the `sin` branch), bootstrap with seed `88172645463325252 ^ RNG_SEED`, `chi2_sf(x, df) = gamma_q(df/2, x/2)`.

Statements proved: `seed_value`; `step_zero`; `rng_out_1`, `rng_out_2`, `rng_out_3`, `state_1`, `state_2`
(values equal to the output of the compiled C program); `uniform_numerator_lt` (`next >> 11 < 2⁵³`);
`gammaQ_nonpos_arg` (`gamma_q(a, x) = 1` for `x ≤ 0`); `bootstrap_p_le_one`.
-/

namespace YMEP.Rng

/-- body of `rng_next` before the multiplication. -/
def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  s ^^^ (s >>> 27)

/-- `rng_next`: returns `(new_state, output)` with `output = new_state * 2685821657736338717`. -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s' := step s
  (s', s' * 2685821657736338717)

/-- `rng_state = 88172645463325252ULL ^ RNG_SEED` with `RNG_SEED = 42`. -/
def seed : UInt64 := 88172645463325252 ^^^ 42

theorem seed_value : seed = 88172645463325294 := by decide

theorem step_zero : step 0 = 0 := by decide

theorem state_1 : (next seed).1 = 3656804822978482887 := by decide
theorem state_2 : (next (next seed).1).1 = 17969935416330688923 := by decide
theorem rng_out_1 : (next seed).2 = 1897350369019702155 := by decide
theorem rng_out_2 : (next (next seed).1).2 = 7663827195780117903 := by decide
theorem rng_out_3 : (next (next (next seed).1).1).2 = 14249600717436701858 := by decide

/-- `rng_uniform` numerator `rng_next() >> 11` is below `2^53`, so `u = numerator·2⁻⁵³ ∈ [0,1)`. -/
theorem uniform_numerator_lt (x : UInt64) : (x >>> 11).toNat < 2 ^ 53 := by
  have h := x.toNat_lt
  simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod] at *
  omega

/-- `gamma_q(a, x)` returns `1` when `x ≤ 0`. -/
noncomputable def gammaQ (_a x : ℝ) (rest : ℝ) : ℝ := if x ≤ 0 then 1 else rest

theorem gammaQ_nonpos_arg {a x rest : ℝ} (h : x ≤ 0) : gammaQ a x rest = 1 := by
  simp [gammaQ, h]

/-- `p_boot = exceed / N_BOOT`, `0 ≤ exceed ≤ N_BOOT`. -/
theorem bootstrap_p_le_one {exceed nboot : ℕ} (h : exceed ≤ nboot) (hn : 0 < nboot) :
    (exceed : ℝ) / nboot ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hn)]
  exact_mod_cast h

end YMEP.Rng
