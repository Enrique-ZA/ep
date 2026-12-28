import YMEP.KinkZeroMode
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Normal connection from the moving strand frame

Local provenance: WP-V5.5 eq. (2.1), A_ij = <n_i, n_j'>.
RSSET primary sources: Mitchell, quant-ph/0001059, section II, eqs. (3)–(5),
https://arxiv.org/html/quant-ph/0001059 ; Schuster–Jaffe, hep-th/0302216,
https://arxiv.org/html/hep-th/0302216 .
Cargo: the moving-frame connection, projected covariant derivative and
explicit shape remainder. No confinement spectrum, material constants,
channel count or quantum curvature potential is imported as local input.
In particular, the classical derivative's positive shape square is not
identified with a thin-layer quantum Hamiltonian's extrapotential.
-/

namespace YMEP.GeometricNormalConnection

open Real Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def connection (e de : ι → V) (i j : ι) : ℝ :=
  inner ℝ (e i) (de j)

noncomputable def frameField (e : ι → V) (a : ι → ℝ) : V := ∑ i, a i • e i
noncomputable def velocity (e de : ι → V) (a da : ι → ℝ) : V :=
  ∑ i, (da i • e i + a i • de i)
noncomputable def covariantComponents (A : ι → ι → ℝ) (a da : ι → ℝ) (i : ι) : ℝ :=
  da i + ∑ j, A i j * a j

omit [Fintype ι] in
/-- Antisymmetry follows by differentiating orthonormality. -/
theorem connection_skew (e : ℝ → ι → V) (de : ι → V) (x : ℝ)
    (he : ∀ s, Orthonormal ℝ (e s))
    (hd : ∀ i, HasDerivAt (fun s => e s i) (de i) x) (i j : ι) :
    connection (e x) de i j = -connection (e x) de j i := by
  have h := (hd i).inner ℝ (hd j)
  have hf : (fun s => inner ℝ (e s i) (e s j)) =
      (fun _ : ℝ => if i = j then (1 : ℝ) else 0) := by
    funext s
    exact (orthonormal_iff_ite.mp (he s)) i j
  rw [hf] at h
  have hz := h.unique (hasDerivAt_const x (if i = j then (1 : ℝ) else 0))
  unfold connection
  rw [real_inner_comm (e x j) (de i)] at hz
  linarith

omit [Fintype ι] in
theorem connection_diagonal (e : ℝ → ι → V) (de : ι → V) (x : ℝ)
    (he : ∀ s, Orthonormal ℝ (e s))
    (hd : ∀ i, HasDerivAt (fun s => e s i) (de i) x) (i : ι) :
    connection (e x) de i i = 0 := by
  have h := connection_skew e de x he hd i i
  linarith

omit [DecidableEq ι] in
/-- This is the actual derivative of the normal-frame section. -/
theorem section_hasDeriv (e : ℝ → ι → V) (a : ℝ → ι → ℝ)
    (de : ι → V) (da : ι → ℝ) (x : ℝ)
    (he : ∀ i, HasDerivAt (fun s => e s i) (de i) x)
    (ha : ∀ i, HasDerivAt (fun s => a s i) (da i) x) :
    HasDerivAt (fun s => frameField (e s) (a s)) (velocity (e x) de (a x) da) x := by
  unfold frameField velocity
  apply HasDerivAt.fun_sum
  intro i _
  exact ((ha i).fun_smul (he i)).congr_deriv (add_comm _ _)

omit [DecidableEq ι] in
/-- Projecting that derivative derives the connection term. -/
theorem velocity_component (e de : ι → V) (he : Orthonormal ℝ e)
    (a da : ι → ℝ) (i : ι) :
    inner ℝ (e i) (velocity e de a da) = covariantComponents (connection e de) a da i := by
  unfold velocity
  rw [sum_add_distrib, inner_add_right, he.inner_right_fintype]
  simp only [inner_sum, inner_smul_right]
  unfold covariantComponents connection
  congr 1
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
/-- For a complete ambient frame every component is retained. -/
theorem velocity_norm (e : OrthonormalBasis ι ℝ V) (de : ι → V) (a da : ι → ℝ) :
    ‖velocity e de a da‖ ^ 2 = ∑ i, covariantComponents (connection e de) a da i ^ 2 := by
  rw [← e.sum_sq_inner_right]
  simp_rw [velocity_component e de e.orthonormal]

noncomputable def normalLift {n : ℕ} (a : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases 0 a

noncomputable def normalCovariant {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ)
    (a da : Fin n → ℝ) (i : Fin n) : ℝ :=
  da i + ∑ j, A i.succ j.succ * a j

/-- The exact ambient kinetic form splits into the normal-covariant action
and the shape term. Codimension is arbitrary, including the author's seven. -/
theorem ambient_normal_split {n : ℕ} (e : OrthonormalBasis (Fin (n + 1)) ℝ V)
    (de : Fin (n + 1) → V) (a da : Fin n → ℝ) :
    ‖velocity e de (normalLift a) (normalLift da)‖ ^ 2 =
      (∑ j, connection e de 0 j.succ * a j) ^ 2 +
      ∑ i, normalCovariant (connection e de) a da i ^ 2 := by
  rw [velocity_norm, Fin.sum_univ_succ]
  simp [covariantComponents, normalLift, normalCovariant, Fin.sum_univ_succ]

/-- The discarded shape term is never silently identified with zero. -/
theorem projected_energy_le_ambient {n : ℕ}
    (e : OrthonormalBasis (Fin (n + 1)) ℝ V) (de : Fin (n + 1) → V) (a da : Fin n → ℝ) :
    (∑ i, normalCovariant (connection e de) a da i ^ 2) ≤
      ‖velocity e de (normalLift a) (normalLift da)‖ ^ 2 := by
  rw [ambient_normal_split]
  exact le_add_of_nonneg_left (sq_nonneg _)

noncomputable def bundleLift {τ ν : Type*} (a : ν → ℝ) : τ ⊕ ν → ℝ :=
  Sum.elim (fun _ => 0) a

noncomputable def bundleNormalCovariant {τ ν : Type*} [Fintype ν]
    (A : (τ ⊕ ν) → (τ ⊕ ν) → ℝ) (a da : ν → ℝ) (i : ν) : ℝ :=
  da i + ∑ j, A (Sum.inr i) (Sum.inr j) * a j

/-- The full embedding split retains every tangent component, including
the author's four-tangent/seven-normal decomposition in eleven dimensions. -/
theorem ambient_bundle_split {τ ν : Type*} [Fintype τ] [Fintype ν]
    [DecidableEq τ] [DecidableEq ν]
    (e : OrthonormalBasis (τ ⊕ ν) ℝ V) (de : (τ ⊕ ν) → V) (a da : ν → ℝ) :
    ‖velocity e de (bundleLift a) (bundleLift da)‖ ^ 2 =
      (∑ k : τ, (∑ j : ν, connection e de (Sum.inl k) (Sum.inr j) * a j) ^ 2) +
      ∑ i : ν, bundleNormalCovariant (connection e de) a da i ^ 2 := by
  rw [velocity_norm, Fintype.sum_sum_type]
  simp [covariantComponents, bundleLift, bundleNormalCovariant, Fintype.sum_sum_type]

theorem bundle_projected_energy_le_ambient {τ ν : Type*} [Fintype τ] [Fintype ν]
    [DecidableEq τ] [DecidableEq ν]
    (e : OrthonormalBasis (τ ⊕ ν) ℝ V) (de : (τ ⊕ ν) → V) (a da : ν → ℝ) :
    (∑ i : ν, bundleNormalCovariant (connection e de) a da i ^ 2) ≤
      ‖velocity e de (bundleLift a) (bundleLift da)‖ ^ 2 := by
  rw [ambient_bundle_split]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- In an oriented normal plane, A_21 is the angular connection. -/
theorem normal_plane_components (A : Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j, A i j = -A j i) (a b da db : ℝ) :
    normalCovariant A ![a, b] ![da, db] 0 = da - A 2 1 * b ∧
    normalCovariant A ![a, b] ![da, db] 1 = db + A 2 1 * a := by
  have h11 : A 1 1 = 0 := by have h := hskew 1 1; linarith
  have h22 : A 2 2 = 0 := by have h := hskew 2 2; linarith
  have h12 := hskew 1 2
  simp [normalCovariant, Fin.sum_univ_succ, h11, h22, h12]
  ring

/-- The complex connection used by EP is exactly this real geometric pair. -/
theorem normal_plane_complex (A : Fin 3 → Fin 3 → ℝ)
    (hskew : ∀ i j, A i j = -A j i) (a b da db : ℝ) :
    (∑ i : Fin 2, normalCovariant A ![a, b] ![da, db] i ^ 2) =
      Complex.normSq (((da : ℂ) + Complex.I * (db : ℂ)) +
        Complex.I * (A 2 1 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))) := by
  obtain ⟨h0, h1⟩ := normal_plane_components A hskew a b da db
  rw [Fin.sum_univ_two, h0, h1, YMEP.KinkZeroMode.covariant_pair]

/-- The complete derivative of a section in an actual moving rank-three
frame gives the existing complex normal kinetic term and its shape square. -/
theorem geometric_complex_split (e : ℝ → OrthonormalBasis (Fin 3) ℝ V)
    (de : Fin 3 → V) (x a b da db : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => e s i) (de i) x) :
    ‖velocity (e x) de (normalLift ![a, b]) (normalLift ![da, db])‖ ^ 2 =
      (connection (e x) de 0 1 * a + connection (e x) de 0 2 * b) ^ 2 +
        Complex.normSq (((da : ℂ) + Complex.I * (db : ℂ)) +
          Complex.I * (connection (e x) de 2 1 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))) := by
  rw [ambient_normal_split]
  rw [normal_plane_complex (connection (e x) de)
    (connection_skew (fun s => e s) de x (fun s => (e s).orthonormal) hd)]
  simp [Fin.sum_univ_two]

/-- Rotating the actual normal frame derives the inhomogeneous gauge term.
Here w is the derivative of its rotation angle, not a second connection. -/
theorem rotated_frame_connection (e de : Fin 2 → V) (he : Orthonormal ℝ e)
    (hskew : ∀ i j, connection e de i j = -connection e de j i)
    (θ w : ℝ) :
    inner ℝ ((-sin θ) • e 0 + cos θ • e 1)
      (((-w * sin θ) • e 0 + cos θ • de 0) +
        ((w * cos θ) • e 1 + sin θ • de 1)) = connection e de 1 0 + w := by
  have h00 : connection e de 0 0 = 0 := by have h := hskew 0 0; linarith
  have h11 : connection e de 1 1 = 0 := by have h := hskew 1 1; linarith
  have h01 := hskew 0 1
  have hee := orthonormal_iff_ite.mp he
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
  simp only [hee, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one]
  change _ = _
  change inner ℝ (e 0) (de 0) = 0 at h00
  change inner ℝ (e 1) (de 1) = 0 at h11
  change inner ℝ (e 0) (de 1) = -inner ℝ (e 1) (de 0) at h01
  rw [h00, h11, h01]
  unfold connection
  linear_combination (inner ℝ (e 1) (de 0) + w) * (sin_sq_add_cos_sq θ)

theorem rotated_first_normal_hasDeriv {e : ℝ → Fin 2 → V} {de : Fin 2 → V}
    {θ : ℝ → ℝ} {x w : ℝ}
    (he : ∀ i, HasDerivAt (fun s => e s i) (de i) x) (hθ : HasDerivAt θ w x) :
    HasDerivAt (fun s => cos (θ s) • e s 0 + sin (θ s) • e s 1)
      (((-w * sin (θ x)) • e x 0 + cos (θ x) • de 0) +
        ((w * cos (θ x)) • e x 1 + sin (θ x) • de 1)) x := by
  exact ((hθ.cos.fun_smul (he 0)).fun_add (hθ.sin.fun_smul (he 1))).congr_deriv (by module)

/-- Normal reparametrization does not change the dimensionless connection
increment: angular rate rescales inversely to the parameter increment. -/
theorem connection_increment (ω ds speed : ℝ) (hs : speed ≠ 0) :
    (ω / speed) * (speed * ds) = ω * ds := by field_simp

end YMEP.GeometricNormalConnection
