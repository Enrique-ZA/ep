import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# YMEP.LoopEnumeration — `particle_2.py` (lattice loops, writhe) and `particle_3.py` (torus knots)

`particle_2.py`: random closed loops on a cubic torus of side `L`; `N = Tw + Wr` with `Tw` set to 0 and
`Wr = (1/4π) Σ_{non-adjacent edge pairs} segment_segment_gauss_integral`.
`particle_3.py`: torus knots `T(p,q)` (coprime `p,q`), centreline at tube radius `r`, push-off at `r + ε`,
`N = round(Lk(γ, γ'))` with the midpoint Gauss sum.

Statements proved: `gaussTerm_swap`, `gaussTerm_neg_left`, `segGauss_swap`; `computeTwist_zero`,
`N_eq_writhe`; `edgePairs_card_*` (number of non-adjacent edge pairs); `radial_dot_self` (unit radial
vector); `push_sub_gamma`; `gamma_periodic`; `coprimePairs_card_*`; `dirs_closed_under_neg`.
-/

namespace YMEP.Loops

open Matrix

/-! ## Gauss integrand (midpoint rule) -/

/-- `(r₁−r₂)·(dr₁×dr₂)/|r₁−r₂|³`. -/
noncomputable def gaussTerm (r1 r2 d1 d2 : Fin 3 → ℝ) : ℝ :=
  ((r1 - r2) ⬝ᵥ (d1 ⨯₃ d2)) / (Real.sqrt ((r1 - r2) ⬝ᵥ (r1 - r2))) ^ 3

/-- Exchanging the two curves leaves the term unchanged. -/
theorem gaussTerm_swap (r1 r2 d1 d2 : Fin 3 → ℝ) :
    gaussTerm r2 r1 d2 d1 = gaussTerm r1 r2 d1 d2 := by
  unfold gaussTerm
  have h1 : r2 - r1 = -(r1 - r2) := by abel
  have h2 : d2 ⨯₃ d1 = -(d1 ⨯₃ d2) := (cross_anticomm d1 d2).symm
  rw [h1, h2, neg_dotProduct, dotProduct_neg, neg_dotProduct_neg, neg_neg]

/-- Reversing the orientation of the first curve changes the sign. -/
theorem gaussTerm_neg_left (r1 r2 d1 d2 : Fin 3 → ℝ) :
    gaussTerm r1 r2 (-d1) d2 = -gaussTerm r1 r2 d1 d2 := by
  unfold gaussTerm
  have : (-d1) ⨯₃ d2 = -(d1 ⨯₃ d2) := by
    ext i
    fin_cases i <;> simp [cross_apply]
  rw [this, dotProduct_neg, neg_div]

/-- `segment_segment_gauss_integral(p1,p2,q1,q2)` of `particle_2.py`. -/
noncomputable def segGauss (p1 p2 q1 q2 : Fin 3 → ℝ) : ℝ :=
  gaussTerm ((1/2 : ℝ) • (p1 + p2)) ((1/2 : ℝ) • (q1 + q2)) (p2 - p1) (q2 - q1)

theorem segGauss_swap (p1 p2 q1 q2 : Fin 3 → ℝ) :
    segGauss q1 q2 p1 p2 = segGauss p1 p2 q1 q2 := by
  unfold segGauss
  exact gaussTerm_swap _ _ _ _

/-! ## Twist and edge pairs (`particle_2.py`) -/

/-- `compute_twist` returns `0.0`. -/
def computeTwist {α : Type*} (_ : α) : ℝ := 0

theorem computeTwist_zero {α : Type*} (v : α) : computeTwist v = 0 := rfl

theorem N_eq_writhe {α : Type*} (v : α) (Wr : ℝ) : computeTwist v + Wr = Wr := by
  simp [computeTwist]

/-- `edge_pairs`: `i < j`, `j ≠ i+1`, and not `(i, j) = (0, n−1)`. -/
def edgePairs (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).product (List.range n)).filter
    fun p => decide (p.1 < p.2 ∧ p.2 ≠ p.1 + 1 ∧ ¬(p.1 = 0 ∧ p.2 = n - 1))

theorem edgePairs_card_3 : (edgePairs 3).length = 0 := by decide
theorem edgePairs_card_4 : (edgePairs 4).length = 2 := by decide
theorem edgePairs_card_5 : (edgePairs 5).length = 5 := by decide
theorem edgePairs_card_6 : (edgePairs 6).length = 9 := by decide
theorem edgePairs_card_7 : (edgePairs 7).length = 14 := by decide
theorem edgePairs_card_8 : (edgePairs 8).length = 20 := by decide
theorem edgePairs_card_10 : (edgePairs 10).length = 35 := by decide

/-- `directions` in `generate_random_loop`. -/
def dirs : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

theorem dirs_closed_under_neg : ∀ d ∈ dirs, (-d.1, -d.2.1, -d.2.2) ∈ dirs := by decide

theorem dirs_length : dirs.length = 6 := rfl

/-! ## Torus knots (`particle_3.py`) -/

/-- `(cos qt cos pt, cos qt sin pt, sin qt)`. -/
noncomputable def radial (p q t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos (q * t) * Real.cos (p * t), Real.cos (q * t) * Real.sin (p * t), Real.sin (q * t)]

/-- Tube centre `(R cos pt, R sin pt, 0)`. -/
noncomputable def tubeCenter (R p t : ℝ) : Fin 3 → ℝ := ![R * Real.cos (p * t), R * Real.sin (p * t), 0]

/-- Centreline point at tube radius `r`. -/
noncomputable def gamma (R r p q t : ℝ) : Fin 3 → ℝ := tubeCenter R p t + r • radial p q t

theorem radial_dot_self (p q t : ℝ) : radial p q t ⬝ᵥ radial p q t = 1 := by
  simp only [radial, dotProduct, Fin.sum_univ_three]
  simp
  nlinarith [Real.sin_sq_add_cos_sq (p * t), Real.sin_sq_add_cos_sq (q * t)]

/-- Push-off minus centreline = `ε • radial`. -/
theorem push_sub_gamma (R r ε p q t : ℝ) :
    gamma R (r + ε) p q t - gamma R r p q t = ε • radial p q t := by
  unfold gamma
  ext i
  simp [add_mul]

/-- `|γ' − γ|² = ε²`. -/
theorem push_dist_sq (R r ε p q t : ℝ) :
    (gamma R (r + ε) p q t - gamma R r p q t) ⬝ᵥ (gamma R (r + ε) p q t - gamma R r p q t) = ε ^ 2 := by
  rw [push_sub_gamma, smul_dotProduct, dotProduct_smul, radial_dot_self]
  simp [smul_eq_mul]; ring

/-- For natural `p, q`, `γ(2π) = γ(0)`. -/
theorem gamma_periodic (R r : ℝ) (p q : ℕ) :
    gamma R r p q (2 * Real.pi) = gamma R r p q 0 := by
  unfold gamma tubeCenter radial
  have hp : Real.cos (p * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi p
  have hq : Real.cos (q * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi q
  have hp' : Real.sin (p * (2 * Real.pi)) = 0 := by
    have := Real.sin_nat_mul_pi (2 * p); push_cast at this; rw [← this]; ring_nf
  have hq' : Real.sin (q * (2 * Real.pi)) = 0 := by
    have := Real.sin_nat_mul_pi (2 * q); push_cast at this; rw [← this]; ring_nf
  ext i
  fin_cases i <;> simp [hp, hq, hp', hq']

/-- `enumerate_knots`: coprime `(p,q)` with `1 ≤ p ≤ pmax`, `1 ≤ q ≤ qmax`. -/
def coprimePairs (pmax qmax : ℕ) : List (ℕ × ℕ) :=
  (((List.range pmax).map (· + 1)).product ((List.range qmax).map (· + 1))).filter
    fun p => Nat.gcd p.1 p.2 = 1

theorem coprimePairs_card_5_5 : (coprimePairs 5 5).length = 19 := by decide
theorem coprimePairs_card_12_12 : (coprimePairs 12 12).length = 91 := by decide

end YMEP.Loops
