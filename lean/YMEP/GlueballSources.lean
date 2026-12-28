import YMEP.BallRows

/-!
# YMEP.GlueballSources — the glueball row against the BESIII measurement of X(2370)

Source check (retrieved 2026-10-31, arXiv API and PDF text):
* arXiv:2312.05324 (BESIII, `J/ψ → γ K⁰_S K⁰_S η′`): `M(X(2370)) = 2395 ± 11 (stat) +26/−94 (syst)` MeV, `Γ = 188 +18/−17 +124/−33` MeV, `0⁻⁺` at `> 11.7σ`;
* arXiv:2503.13286 (BESIII review) and arXiv:2607.20366 (BESIII, `X(2370)` flavor-singlet, glueball interpretation) exist with the quoted titles;
* arXiv:hep-lat/9901004 (Morningstar–Peardon): the glueball masses in MeV (table, PDF text) are `0⁺⁺` 1730(50)(80), `2⁺⁺` 2400(25)(120), `0⁻⁺` 2590(40)(130);
  the number `2395 ± 11 +26/−94` quoted for it in the source list is the BESIII measurement of 2312.05324, not a lattice value.

Statements proved: `glueball_vs_besiii`: the certified glueball mass of Table 3 (`N = 4644`, `2370.4694 ± 5×10⁻⁵` MeV) differs from the BESIII central value by
`−24.53` MeV, and `(m − 2395)/σ₋ ∈ (−0.26, −0.25)` with `σ₋ = √(11² + 94²) ∈ (94.6, 94.7)` MeV (lower-side uncertainty).
-/

namespace YMEP.GlueSrc

open Real

theorem sigma_minus_bounds : 94.6 < √(11 ^ 2 + 94 ^ 2) ∧ √(11 ^ 2 + 94 ^ 2) < 94.7 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem glueball_vs_besiii :
    -24.532 < YMEP.StrandEq.massV YMEP.BR.m0S false 4644 .boson - 2395 ∧
    YMEP.StrandEq.massV YMEP.BR.m0S false 4644 .boson - 2395 < -24.530 ∧
    -0.26 < (YMEP.StrandEq.massV YMEP.BR.m0S false 4644 .boson - 2395) / √(11 ^ 2 + 94 ^ 2) ∧
    (YMEP.StrandEq.massV YMEP.BR.m0S false 4644 .boson - 2395) / √(11 ^ 2 + 94 ^ 2) < -0.25 := by
  have h := YMEP.BR.glueball_mass
  rw [abs_le] at h
  push_cast at h
  obtain ⟨s1, s2⟩ := sigma_minus_bounds
  have hp : 0 < √(11 ^ 2 + 94 ^ 2) := lt_trans (by norm_num : (0 : ℝ) < 94.6) s1
  refine ⟨by linarith [h.1], by linarith [h.2], ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; nlinarith [h.1, h.2]
  · rw [div_lt_iff₀ hp]; nlinarith [h.1, h.2]

end YMEP.GlueSrc
