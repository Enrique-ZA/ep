import YMEP.BallRows
import YMEP.V2Checks
import YMEP.ParticleN

/-!
# YMEP.HeavyCandidates — how far the measured masses determine `N`

Statements proved (all `N ≥ 11`, `δ` the model's, `m₀ = BR.m0S`, `σ` the measurement uncertainty):
* `window`: the general inequality;
* `top_candidates` (`σ = 290`, `K = 562`, `563` odd `N`), `higgs_candidates` (`σ = 110`, `K = 210`, `211`), `W_candidates` (`σ = 13.3`, `K = 20`, `21`), `bottom_candidates` (`σ = 7`, `K = 8`, `9`);
* `charm_candidates`: the odd `N` with `|2N m₀ − 1273.0| ≤ 4.6` are exactly `1243, 1245, 1247, 1249, 1251`.
-/

namespace YMEP.Heavy

open YMEP.BR YMEP.StrandEq

theorem m0S_range : 0.5104265 < m0S ∧ m0S < 0.5104267 := by
  have h := YMEP.V2Checks.m0S_tight
  rw [abs_le] at h
  push_cast at h
  constructor <;> linarith [h.1, h.2]

theorem deltaSlipV_big {N : ℕ} (hN : 11 ≤ N) (rep : Rep) : deltaSlipV false N rep = deltaFree N rep := by
  have h1 : N ≠ 1 := by omega
  have h2 : ¬ N ≤ 10 := by omega
  simp [deltaSlipV, h1, h2]

theorem mass_big {N : ℕ} (hN : 11 ≤ N) (rep : Rep) : massV m0S false N rep = m0S * |(N : ℝ) + deltaFree N rep| := by
  simp [massV, deltaSlipV_big hN]

/-- two masses with `N, N₀ ≥ 11` differ by at most `m₀(|N − N₀| + 4)`. -/
theorem mass_diff {N N0 : ℕ} (hN : 11 ≤ N) (h0 : 11 ≤ N0) (rep : Rep) :
    |massV m0S false N rep - massV m0S false N0 rep| ≤ m0S * (|(N : ℝ) - N0| + 4) := by
  obtain ⟨p1, p2⟩ := m0S_range
  have hm : 0 < m0S := by linarith
  rw [mass_big hN, mass_big h0, ← mul_sub, abs_mul, abs_of_pos hm]
  apply mul_le_mul_of_nonneg_left _ hm.le
  have hd1 := deltaFree_abs_le_two N (by omega) rep
  have hd0 := deltaFree_abs_le_two N0 (by omega) rep
  calc |(|(N : ℝ) + deltaFree N rep| - |(N0 : ℝ) + deltaFree N0 rep|)|
      ≤ |((N : ℝ) + deltaFree N rep) - ((N0 : ℝ) + deltaFree N0 rep)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |((N : ℝ) - N0) + (deltaFree N rep - deltaFree N0 rep)| := by ring_nf
    _ ≤ |(N : ℝ) - N0| + |deltaFree N rep - deltaFree N0 rep| := abs_add_le _ _
    _ ≤ |(N : ℝ) - N0| + (|deltaFree N rep| + |deltaFree N0 rep|) := by gcongr; exact abs_sub _ _
    _ ≤ |(N : ℝ) - N0| + 4 := by linarith

/-- the window: `m₀(K + 4) + ε ≤ σ` puts every odd `N` within `K` of `N₀` inside the measurement band. -/
theorem window {N N0 : ℕ} (hN : 11 ≤ N) (h0 : 11 ≤ N0) (rep : Rep) {M ε σ K : ℝ}
    (hm : |massV m0S false N0 rep - M| ≤ ε) (hK : |(N : ℝ) - N0| ≤ K) (hs : 0.5104267 * (K + 4) + ε ≤ σ) :
    |massV m0S false N rep - M| ≤ σ := by
  obtain ⟨p1, p2⟩ := m0S_range
  have hd := mass_diff hN h0 rep
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hK
  have : m0S * (|(N : ℝ) - N0| + 4) ≤ 0.5104267 * (K + 4) := by
    apply mul_le_mul p2.le (by linarith) (by positivity) (by norm_num)
  calc |massV m0S false N rep - M|
      = |(massV m0S false N rep - massV m0S false N0 rep) + (massV m0S false N0 rep - M)| := by ring_nf
    _ ≤ |massV m0S false N rep - massV m0S false N0 rep| + |massV m0S false N0 rep - M| := abs_add_le _ _
    _ ≤ σ := by linarith

/-- a membership helper: odd `n` with `|n − N₀| ≤ K`. -/
theorem cast_abs_le {n N0 K : ℕ} (h1 : N0 - K ≤ n) (h2 : n ≤ N0 + K) (hK : K ≤ N0) :
    |(n : ℝ) - N0| ≤ K := by
  rw [abs_le]
  have a : (N0 : ℝ) - K ≤ n := by
    have : ((N0 - K : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    rwa [Nat.cast_sub hK] at this
  have b : (n : ℝ) ≤ N0 + K := by exact_mod_cast h2
  constructor <;> linarith

def window_set (N0 K : ℕ) : Finset ℕ := (Finset.Icc (N0 - K) (N0 + K)).filter (fun n => n % 2 = 1)

theorem mem_window {N0 K n : ℕ} (hn : n ∈ window_set N0 K) : N0 - K ≤ n ∧ n ≤ N0 + K := by
  unfold window_set at hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  exact hn.1

theorem top_candidates : ∀ n ∈ window_set 338091 562, |massV m0S false n .fermion - 172570| ≤ 290 := by
  intro n hn
  obtain ⟨a, b⟩ := mem_window hn
  have h := YMEP.BR.top_mass
  rw [abs_le] at h; push_cast at h
  exact window (by omega) (by norm_num) .fermion (M := 172570) (ε := 0.4926)
    (by rw [abs_le]; constructor <;> linarith [h.1, h.2]) (cast_abs_le a b (by norm_num)) (by norm_num)

theorem top_candidates_card : (window_set 338091 562).card = 563 := by decide +kernel

theorem higgs_candidates : ∀ n ∈ window_set 245109 210, |massV m0S false n .boson - 125110| ≤ 110 := by
  intro n hn
  obtain ⟨a, b⟩ := mem_window hn
  have h := YMEP.BR.Higgs_mass
  rw [abs_le] at h; push_cast at h
  exact window (by omega) (by norm_num) .boson (M := 125110) (ε := 0.3734)
    (by rw [abs_le]; constructor <;> linarith [h.1, h.2]) (cast_abs_le a b (by norm_num)) (by norm_num)

theorem higgs_candidates_card : (window_set 245109 210).card = 211 := by decide +kernel

theorem W_candidates : ∀ n ∈ window_set 157455 20, |massV m0S false n .boson - 80369.2| ≤ 13.3 := by
  intro n hn
  obtain ⟨a, b⟩ := mem_window hn
  have h := YMEP.BR.W_mass
  rw [abs_le] at h; push_cast at h
  exact window (by omega) (by norm_num) .boson (M := 80369.2) (ε := 0.3467)
    (by rw [abs_le]; constructor <;> linarith [h.1, h.2]) (cast_abs_le a b (by norm_num)) (by norm_num)

theorem W_candidates_card : (window_set 157455 20).card = 21 := by decide +kernel

theorem bottom_candidates : ∀ n ∈ window_set 8195 8, |massV m0S false n .fermion - 4183| ≤ 7 := by
  intro n hn
  obtain ⟨a, b⟩ := mem_window hn
  have h := YMEP.BR.bottom_mass
  rw [abs_le] at h; push_cast at h
  exact window (by omega) (by norm_num) .fermion (M := 4183) (ε := 0.1455)
    (by rw [abs_le]; constructor <;> linarith [h.1, h.2]) (cast_abs_le a b (by norm_num)) (by norm_num)

theorem bottom_candidates_card : (window_set 8195 8).card = 9 := by decide +kernel

/-- the charm (breather `2N m₀`): the odd `N` within `4.6` MeV of `1273.0` are exactly `1243 … 1251`. -/
theorem charm_candidates (n : ℕ) (hn : n % 2 = 1) :
    |2 * (n : ℝ) * m0S - 1273.0| ≤ 4.6 ↔ n ∈ ({1243, 1245, 1247, 1249, 1251} : Finset ℕ) := by
  obtain ⟨p1, p2⟩ := m0S_range
  constructor
  · intro h
    rw [abs_le] at h
    have hl : 1243 ≤ n := by
      by_contra hc
      have : (n : ℝ) ≤ 1241 := by exact_mod_cast (by omega : n ≤ 1241)
      nlinarith [h.1]
    have hu : n ≤ 1251 := by
      by_contra hc
      have : (1253 : ℝ) ≤ n := by exact_mod_cast (by omega : 1253 ≤ n)
      nlinarith [h.2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [abs_le]
    rcases h with rfl | rfl | rfl | rfl | rfl <;> constructor <;> push_cast <;> nlinarith

end YMEP.Heavy
