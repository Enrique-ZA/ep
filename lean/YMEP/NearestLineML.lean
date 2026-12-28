import YMEP.HeavyCandidates

/-!
# YMEP.NearestLineML — the §6.2 identification rule "nearest line" is maximum-likelihood decoding (D11)

Statements proved: `gaussLik_le_iff` (for `σ > 0`: `L(ℓ_a) ≤ L(ℓ_b) ⇔ |x − ℓ_b| ≤ |x − ℓ_a|`), `charm_ml` (`N = 1247` is the unique maximiser of the Gaussian likelihood among odd `N` for
`x = 1273.0`, `σ = 4.6`), `charm_posterior_le` (with a uniform prior over any finite set of odd `N` containing the five candidates `1243…1251`, the posterior probability of `1247` is `≤ 1/4`):
the data fix the maximum-likelihood integer, with that success probability.
-/

namespace YMEP.MLine

open Real YMEP.BR

/-- Gaussian likelihood of the measurement `x` given the line `ℓ` and uncertainty `σ`. -/
noncomputable def gaussLik (x ℓ σ : ℝ) : ℝ := Real.exp (-((x - ℓ) ^ 2) / (2 * σ ^ 2))

theorem gaussLik_le_iff {x a b σ : ℝ} (hσ : 0 < σ) :
    gaussLik x a σ ≤ gaussLik x b σ ↔ |x - b| ≤ |x - a| := by
  unfold gaussLik
  rw [Real.exp_le_exp]
  have h2 : 0 < 2 * σ ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right h2, neg_le_neg_iff, ← sq_le_sq]

theorem gaussLik_le_one {x ℓ σ : ℝ} : gaussLik x ℓ σ ≤ 1 := by
  unfold gaussLik
  rw [Real.exp_le_one_iff]
  have : 0 ≤ (x - ℓ) ^ 2 / (2 * σ ^ 2) := by positivity
  rw [neg_div]; linarith

theorem gaussLik_pos {x ℓ σ : ℝ} : 0 < gaussLik x ℓ σ := Real.exp_pos _

/-- lower bound `L ≥ 1 − B/(2σ²)` when `(x − ℓ)² ≤ B`. -/
theorem gaussLik_ge {x ℓ σ B : ℝ} (hσ : 0 < σ) (h : (x - ℓ) ^ 2 ≤ B) : 1 - B / (2 * σ ^ 2) ≤ gaussLik x ℓ σ := by
  unfold gaussLik
  have h2 : 0 < 2 * σ ^ 2 := by positivity
  have e : 1 - B / (2 * σ ^ 2) ≤ -((x - ℓ) ^ 2) / (2 * σ ^ 2) + 1 := by
    rw [neg_div]
    have : (x - ℓ) ^ 2 / (2 * σ ^ 2) ≤ B / (2 * σ ^ 2) := div_le_div_of_nonneg_right h h2.le
    linarith
  exact le_trans e (by simpa [add_comm] using Real.add_one_le_exp (-((x - ℓ) ^ 2) / (2 * σ ^ 2)))

/-- the charm line `ℓ_n = 2 n m₀`. -/
noncomputable def charmLik (n : ℕ) : ℝ := gaussLik 1273.0 (2 * (n : ℝ) * m0S) 4.6

/-- `N = 1247` is the unique maximum-likelihood odd `N` for the charm. -/
theorem charm_ml : ∀ n : ℕ, n % 2 = 1 → n ≠ 1247 → charmLik n < charmLik 1247 := by
  intro n hn hne
  obtain ⟨h1, h2⟩ := YMEP.ParticleN.charm_nearest
  have h3 := h2 n hn hne
  unfold charmLik
  have hs : (0 : ℝ) < 4.6 := by norm_num
  by_contra hc
  have hc := not_lt.mp hc
  have := (gaussLik_le_iff (x := 1273.0) (a := 2 * (1247 : ℝ) * m0S) (b := 2 * (n : ℝ) * m0S) hs).1 hc
  rw [abs_sub_comm 1273.0 (2 * (n : ℝ) * m0S), abs_sub_comm 1273.0 (2 * (1247 : ℝ) * m0S)] at this
  have h1' : |2 * ((1247 : ℕ) : ℝ) * m0S - 1273.0| < 0.01 := by simpa using h1
  linarith

/-- the four neighbours carry at least three times the likelihood of `1247`, so its posterior is at most `1/4`. -/
theorem neighbours_ge : 3 * charmLik 1247 ≤ charmLik 1243 + charmLik 1245 + charmLik 1249 + charmLik 1251 := by
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  have hs : (0 : ℝ) < 4.6 := by norm_num
  have l0 : charmLik 1247 ≤ 1 := gaussLik_le_one
  have b1243 : 1 - 16.73 / (2 * 4.6 ^ 2) ≤ charmLik 1243 := by
    unfold charmLik; apply gaussLik_ge hs; push_cast; nlinarith
  have b1251 : 1 - 16.73 / (2 * 4.6 ^ 2) ≤ charmLik 1251 := by
    unfold charmLik; apply gaussLik_ge hs; push_cast; nlinarith
  have b1245 : 1 - 4.2025 / (2 * 4.6 ^ 2) ≤ charmLik 1245 := by
    unfold charmLik; apply gaussLik_ge hs; push_cast; nlinarith
  have b1249 : 1 - 4.2025 / (2 * 4.6 ^ 2) ≤ charmLik 1249 := by
    unfold charmLik; apply gaussLik_ge hs; push_cast; nlinarith
  norm_num at b1243 b1251 b1245 b1249
  linarith

/-- posterior probability of `1247` under a uniform prior over any finite set `S` of odd `N` containing `1243…1251`. -/
theorem charm_posterior_le (S : Finset ℕ) (hS : ({1243, 1245, 1247, 1249, 1251} : Finset ℕ) ⊆ S) :
    charmLik 1247 / ∑ n ∈ S, charmLik n ≤ 1 / 4 := by
  have hpos : ∀ n, 0 < charmLik n := fun n => gaussLik_pos
  have hsub : ∑ n ∈ ({1243, 1245, 1247, 1249, 1251} : Finset ℕ), charmLik n ≤ ∑ n ∈ S, charmLik n :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => (hpos n).le)
  have hfive : ∑ n ∈ ({1243, 1245, 1247, 1249, 1251} : Finset ℕ), charmLik n =
      charmLik 1243 + charmLik 1245 + charmLik 1247 + charmLik 1249 + charmLik 1251 := by
    simp [Finset.sum_insert]; ring
  have hSpos : 0 < ∑ n ∈ S, charmLik n :=
    lt_of_lt_of_le (by rw [hfive]; have := hpos 1243; have := hpos 1245; have := hpos 1247
                       have := hpos 1249; have := hpos 1251; linarith) hsub
  rw [div_le_iff₀ hSpos]
  have := neighbours_ge
  rw [hfive] at hsub
  linarith

/-- the muon (`δ = 0`, lines `m₀ N`): `round(m_μ/m₀) = 207` is the maximum-likelihood integer for every `σ > 0`. -/
theorem muon_ml {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (hn : n ≠ 207) :
    gaussLik YMEP.PlanckConv.mu (m0S * (n : ℝ)) σ < gaussLik YMEP.PlanckConv.mu (m0S * 207) σ := by
  obtain ⟨⟨r1, r2⟩, hother⟩ := YMEP.ParticleN.muon_integral
  obtain ⟨p1, p2⟩ := YMEP.Heavy.m0S_range
  have hm : 0 < m0S := by linarith
  have h1 : |YMEP.PlanckConv.mu / m0S - ((n : ℤ) : ℝ)| > 0.99 := by
    have := hother (n : ℤ) (by intro h; apply hn; exact_mod_cast h)
    exact this
  have h2 : |YMEP.PlanckConv.mu - m0S * 207| < 0.0003 * m0S := by
    have : |YMEP.PlanckConv.mu / m0S - 207| < 0.0003 := by rw [abs_lt]; constructor <;> linarith
    have e : YMEP.PlanckConv.mu - m0S * 207 = m0S * (YMEP.PlanckConv.mu / m0S - 207) := by field_simp
    rw [e, abs_mul, abs_of_pos hm]
    nlinarith [this]
  have h3 : |YMEP.PlanckConv.mu - m0S * (n : ℝ)| > 0.99 * m0S := by
    have e : YMEP.PlanckConv.mu - m0S * (n : ℝ) = m0S * (YMEP.PlanckConv.mu / m0S - ((n : ℤ) : ℝ)) := by
      push_cast; field_simp
    rw [e, abs_mul, abs_of_pos hm]
    nlinarith [h1]
  by_contra hc
  have hc := not_lt.mp hc
  have := (gaussLik_le_iff (x := YMEP.PlanckConv.mu) (a := m0S * 207) (b := m0S * (n : ℝ)) hσ).1 hc
  linarith

end YMEP.MLine
