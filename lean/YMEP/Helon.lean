import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import YMEP.Braid

/-!
# YMEP.Helon — ribbon twists, charge, D₂ coordinates, colour (generator3 / generator4)

Exact (ℚ / ℤ) versions of: `weight_to_twists`, `electric_charge_from_twists`, `d2_coords_from_braid`,
`color_matched_multiply`, `cartan_lambda3/8`.  A₂ weights are written `(a,b)` with `w_x = a/√2`,
`w_y = b/√6`, which makes the matrix `M` rational.

Statements proved: `twists_*` (the eight first-generation twist triples); `sum_twists`, `charge_eq_q`
(`Σ t = 3q`); `d2_coords_left`; `d2_y_sub_x` (`y − x = χ` for all integers `F, χ`);
`e_and_u_same_d2`; `proton_colorless` (`(1,1,1)`); `colorless_assignments` (6 of the 27 colour choices);
`lambda3_up`, `lambda8_up` (numerators of the twist-difference operators on the up-type states).
-/

namespace YMEP.Helon

open YMEP.Braid

/-! ## Twists from the weight lattice (generator4 `weight_to_twists`) -/

/-- Rational form of the matrix `M` of generator4:
    `w_x = a/√2`, `w_y = b/√6`, `q` = charge. Returns `(t₁,t₂,t₃)`. -/
def twistQ (a b : ℚ) (q : ℚ) : ℚ × ℚ × ℚ :=
  (q - a / 2 - b / 6, q + a / 2 - b / 6, q + b / 3)

/-- Sum of the twists is `3q` for **every** weight: the A₂ part cancels. -/
theorem sum_twists (a b q : ℚ) :
    (twistQ a b q).1 + (twistQ a b q).2.1 + (twistQ a b q).2.2 = 3 * q := by
  simp only [twistQ]; ring

/-- Charge from twists, `Q = Σ t / 3` (generator4 `electric_charge_from_twists`). -/
def chargeOf (t : ℚ × ℚ × ℚ) : ℚ := (t.1 + t.2.1 + t.2.2) / 3

theorem charge_eq_q (a b q : ℚ) : chargeOf (twistQ a b q) = q := by
  unfold chargeOf; rw [sum_twists]; ring

-- generator4 weights, in (a, b, q) form.  `w_y = -√(2/3)` ⇒ `b = -2`; `w_x = ∓1/√2` ⇒ `a = ∓1`.
theorem twists_e  : twistQ 0 0 (-1)       = (-1, -1, -1) := by norm_num [twistQ]
theorem twists_nu : twistQ 0 0 0          = (0, 0, 0)    := by norm_num [twistQ]
theorem twists_uR : twistQ 0 (-2) (2/3)   = (1, 1, 0)    := by norm_num [twistQ]
theorem twists_uG : twistQ (-1) 1 (2/3)   = (1, 0, 1)    := by norm_num [twistQ]
theorem twists_uB : twistQ 1 1 (2/3)      = (0, 1, 1)    := by norm_num [twistQ]
theorem twists_dR : twistQ 0 (-2) (-1/3)  = (0, 0, -1)   := by norm_num [twistQ]
theorem twists_dG : twistQ (-1) 1 (-1/3)  = (0, -1, 0)   := by norm_num [twistQ]
theorem twists_dB : twistQ 1 1 (-1/3)     = (-1, 0, 0)   := by norm_num [twistQ]

/-- Quark/lepton charges recovered from the integer twists. -/
theorem charge_u : chargeOf (1, 1, 0) = 2/3 := by norm_num [chargeOf]
theorem charge_d : chargeOf (0, 0, -1) = -1/3 := by norm_num [chargeOf]
theorem charge_e : chargeOf (-1, -1, -1) = -1 := by norm_num [chargeOf]

/-! ## D₂ coordinates and chirality (generator3 `helon_to_5vector`, generator4 `d2_coords_from_braid`) -/

/-- `sgn · idx` of a letter: `s1 ↦ +1`, `s1⁻¹ ↦ −1`, `s2 ↦ +2`, `s2⁻¹ ↦ −2`. -/
def letterVal : Letter → ℤ
  | (.s1, true) => 1
  | (.s1, false) => -1
  | (.s2, true) => 2
  | (.s2, false) => -2

/-- Fermion number `F` of a length-2 braid (0 for other lengths in generator3). -/
def fermionNumber : Word → ℤ
  | [a, b] => letterVal a + letterVal b
  | _ => 0

/-- `x = (F − χ) // 2` (Python floor division = `Int.ediv` for divisor 2). -/
def d2x (F χ : ℤ) : ℤ := (F - χ) / 2
/-- `y = (F + χ) // 2`. -/
def d2y (F χ : ℤ) : ℤ := (F + χ) / 2

/-- `y − x = χ` for every `F` and every integer `χ`. -/
theorem d2_y_sub_x (F χ : ℤ) : d2y F χ - d2x F χ = χ := by
  unfold d2x d2y; omega

/-- generator4 first-generation braid words (left-chiral). -/
def B_NU_L : Word := [S1, S2I]
def B_E_L  : Word := [S1I, S2]
def B_U_L  : Word := [S2, S1I]
def B_D_L  : Word := [S1, S2]

theorem d2_coords_left :
    (d2x (fermionNumber B_NU_L) 1, d2y (fermionNumber B_NU_L) 1) = (-1, 0) ∧
    (d2x (fermionNumber B_E_L) 1,  d2y (fermionNumber B_E_L) 1)  = (0, 1) ∧
    (d2x (fermionNumber B_U_L) 1,  d2y (fermionNumber B_U_L) 1)  = (0, 1) ∧
    (d2x (fermionNumber B_D_L) 1,  d2y (fermionNumber B_D_L) 1)  = (1, 2) := by
  decide

/-- The e⁻ and u braid words have the same `F`, hence the same `(x,y)`. -/
theorem e_and_u_same_d2 : fermionNumber B_E_L = fermionNumber B_U_L := by decide

/-! ## Colour-matched multiplication (proton candidate) -/

/-- generator3/4 `permutation_from_braid`: each letter swaps positions (0,1) or (1,2). -/
def permOf (w : Word) : List ℕ :=
  w.foldl (fun p l =>
    match l.1 with
    | .s1 => [p[1]!, p[0]!, p[2]!]
    | .s2 => [p[0]!, p[2]!, p[1]!]) [0, 1, 2]

/-- Colour labels indexed 0,1,2 = r,g,b. -/
abbrev Tw := ℤ × ℤ × ℤ

def Tw.get (t : Tw) : ℕ → ℤ
  | 0 => t.1 | 1 => t.2.1 | _ => t.2.2

/-- Accumulate a particle's twists onto the colour slots given by `cols`. -/
def addTwists (acc : Tw) (t : Tw) (cols : List ℕ) : Tw :=
  cols.zipIdx.foldl (fun (a : Tw) (c, idx) =>
    match c with
    | 0 => (a.1 + t.get idx, a.2)
    | 1 => (a.1, a.2.1 + t.get idx, a.2.2)
    | _ => (a.1, a.2.1, a.2.2 + t.get idx)) acc

/-- `color_matched_multiply` of generator3/4 for three particles given as `(braid, twists)`. -/
def colorMatched (p1 p2 p3 : Word × Tw) : Tw :=
  let c1 : List ℕ := [0, 1, 2]
  let c2 := (permOf p1.1).map (fun i => c1[i]!)
  let c3 := (permOf p2.1).map (fun i => c2[i]!)
  addTwists (addTwists (addTwists (0, 0, 0) p1.2 c1) p2.2 c2) p3.2 c3

def isColorless (t : Tw) : Bool := t.1 == t.2.1 && t.2.1 == t.2.2

/-- Proton candidate `u_r + u_g + d_b` (generator3/4): twists `(1,1,1)`, colourless, charge `1`. -/
theorem proton_colorless :
    colorMatched (B_U_L, (1, 1, 0)) (B_U_L, (1, 0, 1)) (B_D_L, (-1, 0, 0)) = (1, 1, 1) := by
  decide

/-- The same braid words with *other* colour states: how many of the 27 colour choices of
    `(u, u, d)` come out colourless under the script's rule? -/
def colorlessAssignments : ℕ :=
  let ups : List Tw := [(1, 1, 0), (1, 0, 1), (0, 1, 1)]
  let dns : List Tw := [(0, 0, -1), (0, -1, 0), (-1, 0, 0)]
  (List.product (List.product ups ups) dns).countP fun ((u1, u2), d) =>
    isColorless (colorMatched (B_U_L, u1) (B_U_L, u2) (B_D_L, d))

theorem colorless_assignments : colorlessAssignments = 6 := by decide

/-- Total charge of `(1,1,1)`. -/
theorem proton_charge : chargeOf ((1 : ℚ), 1, 1) = 1 := by norm_num [chargeOf]

/-! ## "Cartan gluons" as twist-difference operators (generator3/4 WALL 2) -/

/-- numerator of `cartan_lambda3` (denominator 2): `t₀ − t₁`. -/
def lam3Num (t : Tw) : ℤ := t.1 - t.2.1
/-- numerator of `cartan_lambda8` (denominator `2√3`): `t₀ + t₁ − 2 t₂`. -/
def lam8Num (t : Tw) : ℤ := t.1 + t.2.1 - 2 * t.2.2

/-- Gell-Mann `λ₃/2` on (r,g,b) has numerators (over 2) `(1,−1,0)`.
    `lam3Num` on the up-type states (r,g,b) is `(0, 1, −1)`. -/
theorem lambda3_up : [lam3Num (1, 1, 0), lam3Num (1, 0, 1), lam3Num (0, 1, 1)] = [0, 1, -1] := by
  decide

theorem lambda3_not_pointwise_gellmann :
    [lam3Num (1, 1, 0), lam3Num (1, 0, 1), lam3Num (0, 1, 1)] ≠ [1, -1, 0] := by decide

/-- Gell-Mann `λ₈/2 = diag(1,1,−2)/(2√3)` has numerators `(1,1,−2)`.
    `lam8Num` on the same states is `(2,−1,−1)`. -/
theorem lambda8_up : [lam8Num (1, 1, 0), lam8Num (1, 0, 1), lam8Num (0, 1, 1)] = [2, -1, -1] := by
  decide

theorem lambda8_not_fundamental : ([-1, -1, 2] : List ℤ) ≠ [-2, 1, 1] := by decide

end YMEP.Helon
