import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YMEP.AlphaParams
import YMEP.PhaseSlip
import YMEP.M0FirstPrinciples
import YMEP.ModelSelection

/-!
# YMEP.ScanCPort — `particles_scan.c`, `particles.c` (and the binaries `particles_scan`, `particles`)

* `particles_scan.c` (`argv: MODE COEFF`): `ξ = α(1 − COEFF·α)` (mode 0) or `α(1 − COEFF·√α)` (mode 1);
  12 particles; output line `SCANRESULT mode coeff chi2 worstz inside BF`.
* `particles.c`: `ξ = α(1 − απ cos²(π/N_c))`, 13 particles (adds `glueball`, 2370 ± 30 MeV, even `N`),
  lepton-ratio closure `R ← N_μ/(1 + δ_e(R))`, ID margin = second-smallest distance / σ_eff,
  `CHECK(label, ours, target, tol)` with `pull = |ours − target|/tol`, `ΔAICc = χ² − 2k_null`,
  `BF = exp(−ΔBIC/2)` with `n = 13`, `k = 0`.
* `alexander_abs(N,θ) = √((1+cos θN)/2)`; `knot_stability`: even → unstable, odd → locked iff `< 1e-10`.

Statements proved: `xi_sg_limit`; `xi_berry_eq_mode0`; `cBerry_bounds`; `lepton_fixed_iff`;
`deltaQEDElectron_eq`; `afried_eq`; `top2Step_fst`, `top2Step_snd`, `top2_ordered`, `top2_fst_le`;
`check_ok_iff`; `bf_particles_bounds`; `dAIC_particles`; `sorted_perm_13`, `sorted_mass_monotone_13`,
`sorted_perm_12`, `sorted_mass_monotone_12`; `alexander_abs_eq`; `alexander_abs_zero_iff`;
`glueball_unstable`; `charm_Ntotal`.
-/

namespace YMEP.ScanC

open Real YMEP.AlphaParams

/-! ## ξ in the scan program -/

noncomputable def xiMode0 (α c : ℝ) : ℝ := α * (1 - c * α)
noncomputable def xiMode1 (α c : ℝ) : ℝ := α * (1 - c * sqrt α)

theorem xi_sg_limit (α : ℝ) : xiMode0 α 0 = α := by simp [xiMode0]

/-- `particles.c`: `ξ = α(1 − απ cos²(π/N_c))` equals mode 0 with `c = π cos²(π/10)`. -/
theorem xi_berry_eq_mode0 (α : ℝ) :
    α * (1 - α * π * cos (π / 10) * cos (π / 10)) = xiMode0 α (π * cos (π / 10) ^ 2) := by
  unfold xiMode0; ring

theorem cBerry_bounds : 2.8414 < π * cos (π / 10) ^ 2 ∧ π * cos (π / 10) ^ 2 < 2.8420 := by
  obtain ⟨a, b⟩ := YMEP.M0.cos_sq_pi_div_ten_bounds
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  constructor <;> nlinarith

/-! ## Lepton-ratio closure (`particles.c`, `n_iter` loop) -/

/-- `δ_e(R) = (α/2π)(1 − ξ ln R) + (α/2π) ξ (ln n/2π)(1 − 1/N_μ)`. -/
noncomputable def deltaE (α ξ n Nmu R : ℝ) : ℝ :=
  deltaQED α ξ (log R) + deltaBE α ξ n 1 Nmu

/-- one iteration: `R_new = (N_μ M₀)/(M₀(1 + δ_e(R)))`. -/
noncomputable def lepStep (α ξ n Nmu R : ℝ) : ℝ := Nmu / (1 + deltaE α ξ n Nmu R)

theorem lepton_fixed_iff {α ξ n Nmu R : ℝ} (h : 1 + deltaE α ξ n Nmu R ≠ 0) :
    lepStep α ξ n Nmu R = R ↔ R * (1 + deltaE α ξ n Nmu R) = Nmu := by
  unfold lepStep
  rw [div_eq_iff h]
  constructor <;> intro e <;> linarith

/-- `delta_QED_electron_fn` of `particles.c` is `deltaQED + deltaBE (N=1, N_ref=N_μ)`. -/
theorem deltaQEDElectron_eq (α ξ n Nmu L : ℝ) :
    (α / (2 * π)) * (1 - ξ * L) + (α / (2 * π)) * ξ * (log n / (2 * π)) * (1 - 1 / Nmu)
      = deltaQED α ξ L + deltaBE α ξ n 1 Nmu := by
  unfold deltaQED deltaBE; ring

/-- `A_FRIEDEL = (1/ξ)(1/R_lep)√(3/4)`. -/
noncomputable def afried (ξ R : ℝ) : ℝ := (1 / ξ) * (1 / R) * sqrt (3 / 4)

theorem afried_eq (ξ r : ℝ) : afried ξ (1 / r) = YMEP.PhaseSlip.AFriedel ξ r := by
  unfold afried YMEP.PhaseSlip.AFriedel
  rw [one_div_one_div]

/-! ## Two smallest distances (ID margin) -/

noncomputable def top2Step (d : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  if x < d.1 then (x, d.1) else if x < d.2 then (d.1, x) else d

theorem top2Step_fst (d : ℝ × ℝ) (x : ℝ) : (top2Step d x).1 = min d.1 x := by
  unfold top2Step
  split_ifs with h1 h2
  · simp [min_eq_right h1.le]
  · simp [min_eq_left (not_lt.mp h1)]
  · simp [min_eq_left (not_lt.mp h1)]

theorem top2Step_snd (d : ℝ × ℝ) (hd : d.1 ≤ d.2) (x : ℝ) :
    (top2Step d x).2 = min d.2 (max d.1 x) := by
  unfold top2Step
  split_ifs with h1 h2
  · simp [max_eq_left h1.le, min_eq_right hd]
  · have := not_lt.mp h1
    simp [max_eq_right this, min_eq_right h2.le]
  · have h3 := not_lt.mp h2
    rw [max_eq_right (hd.trans h3), min_eq_left h3]

/-- the pair stays ordered. -/
theorem top2Step_ordered (d : ℝ × ℝ) (hd : d.1 ≤ d.2) (x : ℝ) :
    (top2Step d x).1 ≤ (top2Step d x).2 := by
  rw [top2Step_fst, top2Step_snd d hd]
  exact le_min ((min_le_left _ _).trans hd) ((min_le_left _ _).trans (le_max_left _ _))

/-- `top2` over a list, starting from `(B, B)` (`B = 1e300`). -/
noncomputable def top2 (B : ℝ) (l : List ℝ) : ℝ × ℝ := l.foldl top2Step (B, B)

theorem top2_ordered (B : ℝ) (l : List ℝ) : (top2 B l).1 ≤ (top2 B l).2 := by
  unfold top2
  suffices h : ∀ (acc : ℝ × ℝ), acc.1 ≤ acc.2 → (l.foldl top2Step acc).1 ≤ (l.foldl top2Step acc).2 from
    h (B, B) le_rfl
  induction l with
  | nil => intro acc h; exact h
  | cons x t ih => intro acc h; exact ih _ (top2Step_ordered acc h x)

theorem top2_fst_le (B : ℝ) (l : List ℝ) (x : ℝ) (hx : x ∈ l) (_hxB : x ≤ B) :
    (top2 B l).1 ≤ x := by
  unfold top2
  suffices h : ∀ (acc : ℝ × ℝ), acc.1 ≤ B → x ∈ l → (l.foldl top2Step acc).1 ≤ x from
    h (B, B) le_rfl hx
  induction l with
  | nil => intro acc _ h; simp at h
  | cons y t ih =>
    intro acc hacc hmem
    simp only [List.foldl_cons]
    have hstep : (top2Step acc y).1 ≤ B := by rw [top2Step_fst]; exact (min_le_left _ _).trans hacc
    rcases List.mem_cons.mp hmem with rfl | ht
    · -- x = y : the first component after this step is ≤ x and later steps only decrease it
      have mono : ∀ (l' : List ℝ) (a : ℝ × ℝ), (l'.foldl top2Step a).1 ≤ a.1 := by
        intro l'
        induction l' with
        | nil => intro a; exact le_rfl
        | cons z u ihu => intro a; simp only [List.foldl_cons]; exact (ihu _).trans (by rw [top2Step_fst]; exact min_le_left _ _)
      exact (mono t _).trans (by rw [top2Step_fst]; exact min_le_right _ _)
    · exact ih ht (top2Step acc y) hstep ht

/-! ## CHECK macro -/

theorem check_ok_iff {ours target tol : ℝ} (htol : 0 < tol) :
    |ours - target| / tol ≤ 1 ↔ |ours - target| ≤ tol := by
  rw [div_le_one htol]

/-! ## Bayes factor and ΔAICc for `n = 13`, `k = 0`, `k_null = 13` -/

theorem dAIC_particles : (0.017719 : ℝ) + 2 * 0 - (0 + 2 * 13) = -25.982281 := by norm_num

theorem bf_particles_bounds :
    (1.724e7 : ℝ) ≤ YMEP.ModelSelection.bf 0.017719 0 13 13 ∧
    YMEP.ModelSelection.bf 0.017719 0 13 13 ≤ 1.7404e7 := by
  rw [YMEP.ModelSelection.bf_formula (by norm_num : (0:ℝ) < 13)]
  have h : ((13 : ℝ) - 0) / 2 = (6 : ℕ) + (1 / 2 : ℝ) := by norm_num
  rw [h, Real.rpow_add (by norm_num : (0:ℝ) < 13), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have s1 : (3.6055 : ℝ) < sqrt 13 := by apply Real.lt_sqrt_of_sq_lt; norm_num
  have s2 : sqrt 13 < (3.6056 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 := add_one_le_exp (-0.017719 / 2 : ℝ)
  have e2 : exp (-0.017719 / 2 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hp : (0:ℝ) < 13 ^ 6 := by norm_num
  constructor <;> nlinarith [mul_pos hp (show (0:ℝ) < sqrt 13 by linarith)]

/-! ## Particle ordering arrays -/

/-- measured masses (MeV) in `particles.c` array order: e, μ, τ, u, d, s, c, glueball, b, t, W, Z, H. -/
def mass13 : List ℚ :=
  [0.51099895, 105.6583745, 1776.93, 2.16, 4.70, 93.5, 1273.0, 2370.0, 4183.0, 172570.0,
   80369.2, 91188.0, 125110.0]

def sorted13 : List ℕ := [0, 3, 4, 5, 1, 6, 2, 7, 8, 10, 11, 12, 9]

theorem sorted_perm_13 : sorted13.Perm (List.range 13) := by decide

theorem sorted_mass_monotone_13 :
    List.Pairwise (· ≤ ·) (sorted13.map fun i => mass13.getD i 0) := by
  simp only [sorted13, mass13, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil]
  norm_num [List.getD]

/-- `particles_scan.c` array order: e, μ, τ, u, d, s, c, b, t, W, Z, H. -/
def mass12 : List ℚ :=
  [0.51099895, 105.6583745, 1776.93, 2.16, 4.70, 93.5, 1273.0, 4183.0, 172570.0,
   80369.2, 91188.0, 125110.0]

def sorted12 : List ℕ := [0, 3, 4, 5, 1, 6, 2, 7, 9, 10, 11, 8]

theorem sorted_perm_12 : sorted12.Perm (List.range 12) := by decide

theorem sorted_mass_monotone_12 :
    List.Pairwise (· ≤ ·) (sorted12.map fun i => mass12.getD i 0) := by
  simp only [sorted12, mass12, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil]
  norm_num [List.getD]

/-- the glueball is searched among even `N` and `knot_stability` of an even `N` is `unstable`. -/
theorem glueball_unstable : YMEP.M0.stab 4644 = .unstable := by decide

theorem charm_Ntotal : 2 * 1247 = 2494 := by norm_num

/-! ## `alexander_abs` -/

/-- `alexander_abs(N, θ) = √((1 + cos θN)/2) = |cos(θN/2)|`. -/
theorem alexander_abs_eq (x : ℝ) : sqrt ((1 + cos x) / 2) = |cos (x / 2)| := by
  have h : (1 + cos x) / 2 = cos (x / 2) ^ 2 := by
    rw [Real.cos_sq (x / 2)]
    have : 2 * (x / 2) = x := by ring
    rw [this]; ring
  rw [h, sqrt_sq_eq_abs]

/-- `figures_particles.py`: `√((1+cos x)² + sin² x)/2 = |cos(x/2)|` (same quantity). -/
theorem alexander_abs_py (x : ℝ) : sqrt ((1 + cos x) ^ 2 + sin x ^ 2) / 2 = |cos (x / 2)| := by
  have h : (1 + cos x) ^ 2 + sin x ^ 2 = (2 * cos (x / 2)) ^ 2 := by
    have h1 : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
      have := Real.cos_sq (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at this; linarith
    nlinarith [sin_sq_add_cos_sq x]
  rw [h, sqrt_sq_eq_abs, abs_mul]
  norm_num

/-- With `θ = 2π/10`: `alexander_abs(N, θ) = 0 ↔ N mod 10 = 5`. -/
theorem alexander_abs_zero_iff (N : ℕ) :
    sqrt ((1 + cos (2 * π / 10 * N)) / 2) = 0 ↔ N % 10 = 5 := by
  rw [alexander_abs_eq, abs_eq_zero, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h : (N : ℝ) = 5 * (2 * k + 1) := by
      have hp := pi_ne_zero
      field_simp at hk
      nlinarith [hk, pi_pos]
    have h2 : (N : ℤ) = 5 * (2 * k + 1) := by exact_mod_cast h
    omega
  · intro h
    refine ⟨((N / 10 : ℕ) : ℤ), ?_⟩
    have hN : (N : ℝ) = 5 + 10 * ((N / 10 : ℕ) : ℝ) := by
      have : N = 5 + 10 * (N / 10) := by omega
      exact_mod_cast this
    simp only [Int.cast_natCast]
    rw [show 2 * π / 10 * (N : ℝ) / 2 = π * N / 10 by ring, hN]
    ring

end YMEP.ScanC
