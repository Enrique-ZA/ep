import YMEP.V2Checks
import YMEP.YMScales
import YMEP.Transmutation
import YMEP.M0FirstPrinciples
import YMEP.V2Chain

/-!
# YMEP.PlanckConvention — the `√(8π)` of `M*_Pl` among the standard Planck conventions; the dimension
-/

namespace YMEP.PlanckConv

open Real

/-- if `a < x < b` and no integer lies in `[a − 0.2, b + 0.2]`, `x` is farther than `0.2` from every integer. -/
theorem far_from_int {x a b : ℝ} (k0 : ℤ) (ha : a < x) (hb : x < b) (h1 : (k0 : ℝ) + 0.2 < a) (h2 : b < k0 + 1 - 0.2) :
    ∀ k : ℤ, 0.2 < |x - k| := by
  intro k
  by_cases hk : k ≤ k0
  · have : (k : ℝ) ≤ k0 := by exact_mod_cast hk
    rw [lt_abs]; left; linarith
  · have : (k0 : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : k0 + 1 ≤ k)
    rw [lt_abs]; right; linarith

noncomputable def mu : ℝ := 105.6583745

theorem ratio_eight_pi : 206.9999 < mu / YMEP.BR.m0S ∧ mu / YMEP.BR.m0S < 207.0002 := by
  have h := YMEP.V2Checks.m0S_tight
  rw [abs_le] at h
  push_cast at h
  have hp : 0 < YMEP.BR.m0S := by linarith [h.1]
  unfold mu
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [h.1, h.2]
  · rw [div_lt_iff₀ hp]; nlinarith [h.1, h.2]

theorem sqrt2_bounds : 1.4142 < √2 ∧ √2 < 1.4143 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt8pi_bounds : 5.013 < √(8 * π) ∧ √(8 * π) < 5.0133 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · apply Real.lt_sqrt_of_sq_lt; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- `m_μ/m₀` for `M = M_P/√c` is `(m_μ/m₀^{(8π)}) · √c/√(8π)`; the four conventions. -/
theorem integrality_selects_8pi :
    (∃ k : ℤ, |mu / YMEP.BR.m0S - k| ≤ 1e-3) ∧
    (∀ k : ℤ, 0.2 < |mu / (YMEP.BR.m0S * √(8 * π)) - k|) ∧
    (∀ k : ℤ, 0.2 < |mu / (YMEP.BR.m0S * √2) - k|) ∧
    (∀ k : ℤ, 0.2 < |mu / (YMEP.BR.m0S / √2) - k|) := by
  obtain ⟨r1, r2⟩ := ratio_eight_pi
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  obtain ⟨t1, t2⟩ := sqrt8pi_bounds
  have hp : 0 < YMEP.BR.m0S := by
    have h := YMEP.V2Checks.m0S_tight
    rw [abs_le] at h
    push_cast at h
    linarith [h.1]
  refine ⟨⟨207, ?_⟩, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> push_cast <;> nlinarith [r1, r2]
  · -- c = 1 : ratio = r8 / √(8π) ≈ 41.29
    have e : mu / (YMEP.BR.m0S * √(8 * π)) = (mu / YMEP.BR.m0S) / √(8 * π) := by
      rw [div_div]
    rw [e]
    have a1 : 41.28 < (mu / YMEP.BR.m0S) / √(8 * π) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    have a2 : (mu / YMEP.BR.m0S) / √(8 * π) < 41.30 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact far_from_int 41 a1 a2 (by norm_num) (by norm_num)
  · -- c = 4π : ratio = r8 / √2 ≈ 146.37
    have e : mu / (YMEP.BR.m0S * √2) = (mu / YMEP.BR.m0S) / √2 := by rw [div_div]
    rw [e]
    have a1 : 146.3 < (mu / YMEP.BR.m0S) / √2 := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    have a2 : (mu / YMEP.BR.m0S) / √2 < 146.5 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact far_from_int 146 a1 a2 (by norm_num) (by norm_num)
  · -- c = 16π : ratio = r8 · √2 ≈ 292.74
    have e : mu / (YMEP.BR.m0S / √2) = (mu / YMEP.BR.m0S) * √2 := by
      field_simp
    rw [e]
    have a1 : 292.7 < (mu / YMEP.BR.m0S) * √2 := by nlinarith
    have a2 : (mu / YMEP.BR.m0S) * √2 < 292.79 := by nlinarith
    exact far_from_int 292 a1 a2 (by norm_num) (by norm_num)

/-- the YM paper's adjoint coefficient `u = dim G · e^{−h^∨/β}` is `dim G` times the normalised ratio `rc(2h^∨, β)` (`C₂(adj) = 2h^∨`). -/
theorem uAdj_eq_dim_mul_rc (dimG hvee β : ℝ) :
    YMEP.YMScales.uAdj dimG hvee β = dimG * YMEP.HeatKernel.rc (2 * hvee) β := by
  unfold YMEP.YMScales.uAdj YMEP.HeatKernel.rc
  congr 2
  ring


/-! ### `√(8π)`: the canonical normalisation of the Einstein–Hilbert action (gr-qc/0609060 + canonical `½`) -/

/-- `d = 4`: the Einstein–Hilbert coefficient `1/K²` of gr-qc/0609060, `K² = (2(d−2)/(d−3)) Vol(S^{d−2}) G`, with `Vol(S²) = 4π`, is `1/(16πG)`. -/
theorem K_sq_d4 (G : ℝ) : (2 * ((4 : ℝ) - 2) / ((4 : ℝ) - 3)) * (4 * π) * G = 16 * π * G := by ring

/-- the action `(1/K²) R = (M²/2) R` (kinetic term `½` as for a canonically normalised field) has `M² = 2/K² = 1/(8πG)`; hence `M = M_Pl/√(8π)` with `M_Pl² = 1/G`. -/
theorem reduced_planck_sq {G M : ℝ} (hG : 0 < G) :
    1 / (16 * π * G) = M ^ 2 / 2 ↔ M ^ 2 = 1 / (8 * π * G) := by
  have hp : 0 < π := Real.pi_pos
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

theorem reduced_planck_eq {G : ℝ} (hG : 0 < G) :
    (1 / (8 * π * G)) = (1 / G) / (8 * π) := by
  have hp : 0 < π := Real.pi_pos
  field_simp

/-! ### `Lk·N_c^d/dim SO(6)`: lattice trace over adjoint trace; uniform share by symmetry -/

/-- the heat-kernel trace at `t = 0` is the trace of the identity: the dimension of the space. On the lattice `(Z/10)³` it is `10³ = 1000`. -/
theorem heatTrace0_lattice : Matrix.trace (1 : Matrix (Fin 3 → Fin 10) (Fin 3 → Fin 10) ℝ) = 1000 := by
  rw [Matrix.trace_one]; simp

/-- the adjoint of `SO(6)` has basis the pairs `{i, j} ⊂ {1..6}` (`e_ij`); the trace of the identity is `C(6,2) = 15`. -/
abbrev Pairs := {s : Finset (Fin 6) // s.card = 2}

instance : Nonempty Pairs := ⟨⟨{0, 1}, by decide⟩⟩

theorem card_pairs : Fintype.card Pairs = 15 := by decide

theorem heatTrace0_adjoint : Matrix.trace (1 : Matrix Pairs Pairs ℝ) = 15 := by
  rw [Matrix.trace_one, card_pairs]; norm_num

/-- the ratio of the two `t = 0` heat traces is `1000/15`. -/
theorem trace_ratio : Matrix.trace (1 : Matrix (Fin 3 → Fin 10) (Fin 3 → Fin 10) ℝ) /
    Matrix.trace (1 : Matrix Pairs Pairs ℝ) = 1000 / 15 := by
  rw [heatTrace0_lattice, heatTrace0_adjoint]

/-- the permutation group of the six coordinates acts transitively on the pairs. -/
theorem pairs_transitive (s t : Pairs) : ∃ σ : Equiv.Perm (Fin 6), s.1.map σ.toEmbedding = t.1 :=
  Equiv.Perm.exists_map_finset_eq s.1 t.1 (by rw [s.2, t.2])

/-- a weight on a finite set that is constant on the orbit relation of a transitive action and has total `V` gives `V/d` to each point. -/
theorem uniform_share {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) (V : ℝ)
    (hsum : ∑ i, w i = V) (hconst : ∀ i j, w i = w j) (i : ι) :
    w i = V / Fintype.card ι := by
  have : ∑ j, w j = Fintype.card ι * w i := by
    rw [Finset.sum_congr rfl (fun j _ => hconst j i)]; simp
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← hsum, this]; field_simp

/-- `V = 1000` sites distributed over the 15 generators with a weight invariant under the coordinate permutations: each generator carries `1000/15`. -/
theorem sites_per_generator (w : Pairs → ℝ) (hsum : ∑ i, w i = 1000)
    (hinv : ∀ (σ : Equiv.Perm (Fin 6)) (s t : Pairs), s.1.map σ.toEmbedding = t.1 → w s = w t) (i : Pairs) :
    w i = 1000 / 15 := by
  have : Nonempty Pairs := ⟨⟨{0, 1}, by decide⟩⟩
  have h := uniform_share w 1000 hsum (fun i j => by
    obtain ⟨σ, hσ⟩ := pairs_transitive i j
    exact hinv σ i j hσ) i
  rw [h, card_pairs]; norm_num

/-! ### Symmetrisation (Reynolds operator): the share is forced, not chosen

For an *arbitrary* assignment `w` of weight to the 15 generators, averaging over the coordinate permutations gives a permutation-invariant assignment of the same total, and that average is `total/15`
whatever `w` was (`symmetrised_share`). -/

/-- the action of a coordinate permutation on the pairs. -/
def act (σ : Equiv.Perm (Fin 6)) (s : Pairs) : Pairs := ⟨s.1.map σ.toEmbedding, by rw [Finset.card_map]; exact s.2⟩

theorem act_mul (σ τ : Equiv.Perm (Fin 6)) (s : Pairs) : act (σ * τ) s = act σ (act τ s) :=
  Subtype.ext (by
    show s.1.map (σ * τ).toEmbedding = (s.1.map τ.toEmbedding).map σ.toEmbedding
    rw [Finset.map_map]; rfl)

theorem act_one (s : Pairs) : act 1 s = s :=
  Subtype.ext (by
    show s.1.map (1 : Equiv.Perm (Fin 6)).toEmbedding = s.1
    have h : (1 : Equiv.Perm (Fin 6)).toEmbedding = Function.Embedding.refl _ := rfl
    rw [h, Finset.map_refl])

/-- `act σ` as a bijection of the pairs. -/
def actEquiv (σ : Equiv.Perm (Fin 6)) : Pairs ≃ Pairs where
  toFun := act σ
  invFun := act σ⁻¹
  left_inv s := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv s := by rw [← act_mul, mul_inv_cancel, act_one]

/-- the average of `w` over the coordinate permutations. -/
noncomputable def sym (w : Pairs → ℝ) (s : Pairs) : ℝ :=
  (∑ σ : Equiv.Perm (Fin 6), w (act σ s)) / (Fintype.card (Equiv.Perm (Fin 6)) : ℝ)

theorem sym_const (w : Pairs → ℝ) (s t : Pairs) : sym w s = sym w t := by
  obtain ⟨τ, hτ⟩ := pairs_transitive s t
  have ht : act τ s = t := Subtype.ext hτ
  have key : ∑ σ : Equiv.Perm (Fin 6), w (act σ t) = ∑ σ : Equiv.Perm (Fin 6), w (act σ s) := by
    rw [← ht]
    calc ∑ σ : Equiv.Perm (Fin 6), w (act σ (act τ s))
        = ∑ σ : Equiv.Perm (Fin 6), w (act (σ * τ) s) := by simp only [act_mul]
      _ = ∑ σ : Equiv.Perm (Fin 6), w (act σ s) :=
        Equiv.sum_comp (Equiv.mulRight τ) (fun σ => w (act σ s))
  unfold sym
  rw [key]

theorem sum_sym (w : Pairs → ℝ) : ∑ s, sym w s = ∑ s, w s := by
  have hn : (Fintype.card (Equiv.Perm (Fin 6)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sym
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ σ : Equiv.Perm (Fin 6), ∑ s, w (act σ s) = ∑ s, w s := fun σ =>
    Equiv.sum_comp (actEquiv σ) w
  rw [Finset.sum_congr rfl (fun σ _ => this σ)]
  simp

/-- averaging an arbitrary assignment over the permutations gives total/15 to every generator. -/
theorem symmetrised_share (w : Pairs → ℝ) (i : Pairs) : sym w i = (∑ s, w s) / 15 := by
  have h := uniform_share (sym w) (∑ s, w s) (sum_sym w) (sym_const w) i
  rw [h, card_pairs]; norm_num

/-! ### Assembly: `m₀ = (1000/15)·M*·α^D·[bracket]` from additivity over sites and symmetry over generators

Hypotheses (the model's structure, each used above): (i) every lattice site contributes the dimensionally transmuted scale `Λ = M exp(−2π/(b α_g))` (`Transmutation.Lambda`) with the
transmutation condition `2π/(b α_g) = D·C/(2β)` and per-plaquette ratio `rc C β = α` (area law), (ii) the masses `w` attributed to the 15 generators add up to the sum over the `10³` sites,
(iii) `w` is invariant under the coordinate permutations (the generators are not distinguished).  Conclusion: each generator carries `(1000/15)·M·α^D`, and the model's `m₀` is that times the bracket. -/

theorem generator_mass_from_sites {C β M b αg : ℝ} (hM : 0 < M) (D : ℕ)
    (hratio : YMEP.HeatKernel.rc C β = YMEP.AlphaParams.alpha)
    (htrans : 2 * π / (b * αg) = D * (C / (2 * β)))
    (w : Pairs → ℝ)
    (hadd : ∑ i, w i = ∑ _x : Fin 3 → Fin 10, YMEP.Transmutation.Lambda M b αg)
    (hinv : ∀ (σ : Equiv.Perm (Fin 6)) (s t : Pairs), s.1.map σ.toEmbedding = t.1 → w s = w t) (i : Pairs) :
    w i = (1000 / 15 : ℝ) * M * YMEP.AlphaParams.alpha ^ D := by
  have hL : YMEP.Transmutation.Lambda M b αg = M * YMEP.AlphaParams.alpha ^ D := by
    rw [YMEP.Transmutation.Lambda_eq_wilsonDiag D hM htrans, YMEP.HeatKernel.alphaD_area_law D hratio]
  have have_sum : ∑ i, w i = 1000 * (M * YMEP.AlphaParams.alpha ^ D) := by
    rw [hadd]; simp [hL]
  have h := uniform_share w (1000 * (M * YMEP.AlphaParams.alpha ^ D)) have_sum (fun i j => by
    obtain ⟨σ, hσ⟩ := pairs_transitive i j
    exact hinv σ i j hσ) i
  rw [h, card_pairs]; push_cast; ring

/-- the model's `m₀` (with `Lk = 1`, `N_c^d = 1000`, `dim SO(6) = 15`) is the per-generator mass times the radiative bracket. -/
theorem m0_eq_generator_mass_mul_bracket (M α c : ℝ) (D : ℕ) :
    YMEP.M0.m0Formula 1 1000 15 M α D c = ((1000 / 15 : ℝ) * M * α ^ D) * (1 + α * c * (1 + α * (1 - D))) := by
  unfold YMEP.M0.m0Formula; ring

/-! ### Unconditional form: the model's `m₀` with the structure as definitions

No hypotheses: the scale `β_α` is *defined* by `rc C β = α` (`betaAlpha`, `rc_betaAlpha`, `exists_unique_beta`), the coupling product `b·α_g` is *defined* by the transmutation condition,
each lattice site contributes `Λ(M)`, and the generator mass is the permutation average (`sym`) of an arbitrary assignment of the site total (here all of it placed on one generator); by `symmetrised_share` the result is `total/15` for every such assignment. -/

open YMEP.V2Chain in
/-- the scale at which the `SO(6)`-fundamental-type ratio (`C = 3/2`) equals `α`. -/
noncomputable def betaStar : ℝ := YMEP.V2Chain.hypsAreaFundamental.β

/-- `b·α_g` fixed by the transmutation condition `2π/(b α_g) = 11·C/(2β)`. -/
noncomputable def bStar : ℝ := 2 * π / (11 * (3 / 2 / (2 * betaStar)))

/-- the scale contributed by one lattice site. -/
noncomputable def siteScale (M : ℝ) : ℝ := YMEP.Transmutation.Lambda M bStar 1

/-- the total over the `10³` sites. -/
noncomputable def siteTotal (M : ℝ) : ℝ := ∑ _x : Fin 3 → Fin 10, siteScale M

/-- the mass of one generator: the uniform share of the site total over the 15 generators. -/
noncomputable def genMass (M : ℝ) : Pairs → ℝ :=
  sym (fun j => if j = Classical.arbitrary Pairs then siteTotal M else 0)

theorem genMass_eq (M : ℝ) (i : Pairs) : genMass M i = siteTotal M / 15 := by
  unfold genMass
  rw [symmetrised_share]
  simp

theorem siteScale_eq (M : ℝ) (hM : 0 < M) : siteScale M = M * YMEP.AlphaParams.alpha ^ 11 := by
  have H := YMEP.V2Chain.hypsAreaFundamental
  have hβ : 0 < betaStar := YMEP.V2Chain.hypsAreaFundamental.hβ
  have hC : (0 : ℝ) < 3 / 2 := by norm_num
  have hq : 0 < (3 / 2 : ℝ) / (2 * betaStar) := by positivity
  have hb : bStar ≠ 0 := by unfold bStar; positivity
  have htrans : 2 * π / (bStar * 1) = (11 : ℕ) * ((3 / 2) / (2 * betaStar)) := by
    unfold bStar
    have hp : π ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
  have hratio : YMEP.HeatKernel.rc (3 / 2) betaStar = YMEP.AlphaParams.alpha :=
    YMEP.V2Chain.hypsAreaFundamental.ratio
  unfold siteScale
  rw [YMEP.Transmutation.Lambda_eq_wilsonDiag 11 hM htrans, YMEP.HeatKernel.alphaD_area_law 11 hratio]

/-- **D7 prefactor.** For every `M > 0`, each generator carries `(1000/15)·M·α^11`, and the model's `m₀` is that times the radiative bracket; with `M = M*_Pl` (`M² = 1/(8πG)`, `reduced_planck_sq`). -/
theorem m0_derived (M : ℝ) (hM : 0 < M) (c : ℝ) (i : Pairs) :
    genMass M i = (1000 / 15 : ℝ) * M * YMEP.AlphaParams.alpha ^ 11 ∧
    YMEP.M0.m0Formula 1 1000 15 M YMEP.AlphaParams.alpha 11 c =
      genMass M i * (1 + YMEP.AlphaParams.alpha * c * (1 + YMEP.AlphaParams.alpha * (1 - 11))) := by
  have h : genMass M i = (1000 / 15 : ℝ) * M * YMEP.AlphaParams.alpha ^ 11 := by
    rw [genMass_eq]
    unfold siteTotal
    rw [Finset.sum_const, siteScale_eq M hM]
    simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  unfold YMEP.M0.m0Formula
  push_cast; ring

/-- the generator masses are permutation-invariant and add to the site total. -/
theorem genMass_invariant_sum (M : ℝ) :
    (∀ s t : Pairs, genMass M s = genMass M t) ∧ ∑ i, genMass M i = siteTotal M := by
  refine ⟨fun s t => by rw [genMass_eq, genMass_eq], ?_⟩
  simp only [genMass_eq]
  rw [Finset.sum_const, Finset.card_univ, card_pairs]
  simp
  ring

/-- the scripts' `m₀` (`BallRows.m0S`) is the generator mass at `M = M*_Pl` times the bracket with `c = cos²(π/10)`. -/
theorem m0S_derived (i : Pairs) :
    YMEP.BR.m0S = genMass YMEP.V2Constants.mPlStarScriptMeV i *
      (1 + YMEP.AlphaParams.alpha * cos (π / 10) ^ 2 * (1 + YMEP.AlphaParams.alpha * (1 - 11))) := by
  have hM : 0 < YMEP.V2Constants.mPlStarScriptMeV := by
    linarith [YMEP.V2Constants.mPlStarScript_bounds.1]
  exact (m0_derived _ hM (cos (π / 10) ^ 2) i).2

end YMEP.PlanckConv
