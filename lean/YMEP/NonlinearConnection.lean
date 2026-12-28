import YMEP.NonlinearBoundary
import YMEP.BoundaryPhase

/-!
# Connection induced by the normalized nonlinear boundary action

RSSET provenance: van der Schaft–Besselink–Huijzer,
https://arxiv.org/html/2403.00400v2 , the Hessian of a reduced energy as its
linearized boundary response. Graph scattering uses the Cayley transform,
already sourced and proved in BoundaryPhase.lean.

The local channel is the nonlinear cosine-pinned strand. Dividing its action
by the stiffness scale sqrt(g) is the normalized kink-width coordinate
convention; the full unit-kink energy in this convention is eight. A common
positive rescaling of bulk and boundary actions leaves the variational
equations unchanged. n independent unit channels with a common trace are
the ideal-channel prescription already stated in EP section 6.2.

The action, its flux, and its Hessian are kept distinct. Only the Hessian is
inserted into the linear Cayley scattering formula.
-/

namespace YMEP.NonlinearConnection

open Real

noncomputable def channelAction (n : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ) * 4 * (1 - cos (a / 2))
noncomputable def channelFlux (n : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ) * 2 * sin (a / 2)
noncomputable def linearResponse (n : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ) * cos (a / 2)

/-- Restore the local stiffness after transferring only the normalized action. -/
theorem normalized_channel {g : ℝ} (hg : 0 < g) (n : ℕ) (a : ℝ) :
    (n : ℝ) * YMEP.NonlinearBoundary.boundaryAction g a / sqrt g = channelAction n a := by
  unfold YMEP.NonlinearBoundary.boundaryAction channelAction
  have hs : sqrt g ≠ 0 := (sqrt_pos.mpr hg).ne'
  field_simp


theorem channelAction_hasDeriv (n : ℕ) (a : ℝ) :
    HasDerivAt (channelAction n) (channelFlux n a) a := by
  unfold channelAction
  exact ((((hasDerivAt_id a).div_const 2).cos.const_sub 1).const_mul ((n : ℝ) * 4)).congr_deriv
    (by dsimp [channelFlux]; ring)

theorem channelFlux_hasDeriv (n : ℕ) (a : ℝ) :
    HasDerivAt (channelFlux n) (linearResponse n a) a := by
  unfold channelFlux
  exact ((((hasDerivAt_id a).div_const 2).sin).const_mul ((n : ℝ) * 2)).congr_deriv
    (by dsimp [linearResponse]; ring)

theorem vacuum_linearResponse (n : ℕ) : linearResponse n 0 = (n : ℝ) := by
  simp [linearResponse]

theorem response_bound (n : ℕ) (a : ℝ) : |linearResponse n a| ≤ (n : ℝ) := by
  unfold linearResponse
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (a / 2)) (Nat.cast_nonneg n)

/-- Exact nonlinear action versus its vacuum response; no finite-amplitude
constant-impedance assertion is made. -/
theorem response_near_vacuum (n : ℕ) :
    Filter.Tendsto (linearResponse n) (nhds 0) (nhds (n : ℝ)) := by
  have hc : Continuous (linearResponse n) := by unfold linearResponse; fun_prop
  simpa only [vacuum_linearResponse] using hc.tendsto 0

/-- The induced unitary connection at any linearization state is explicit. -/
theorem scattering_connection (n : ℕ) (a k : ℝ) (hk : 0 < k) :
    YMEP.BoundaryPhase.cayley (linearResponse n a) k =
      Complex.exp (Complex.I * ((-2 * arctan (((n : ℝ) * cos (a / 2)) / k) : ℝ) : ℂ)) := by
  exact YMEP.BoundaryPhase.cayley_eq_exp hk

theorem vacuum_scattering_connection (n : ℕ) (k : ℝ) (hk : 0 < k) :
    YMEP.BoundaryPhase.cayley (linearResponse n 0) k =
      Complex.exp (Complex.I * ((-2 * arctan ((n : ℝ) / k) : ℝ) : ℂ)) := by
  rw [vacuum_linearResponse]
  exact YMEP.BoundaryPhase.cayley_eq_exp hk

/-- Within the independent ideal-channel and vacuum-linearization model,
the response n is derived from the nonlinear action rather than assumed. -/
theorem induced_frozen_slip (n : ℕ) (α N : ℝ) (hN : N ≠ 0) :
    YMEP.BoundaryPhase.bareSlip 2 (linearResponse n 0) N * (1 + α * ((n : ℝ) + π)) =
      YMEP.AlphaParams.deltaPN α (n : ℝ) N := by
  rw [vacuum_linearResponse]
  exact YMEP.BoundaryPhase.dressedSlip_eq_deltaPN α n N hN

theorem ten_channel_response : linearResponse 10 0 = 10 := by
  simpa using vacuum_linearResponse 10

/-- A check on the exact invariant to be transported: identifying the real
strand trace fraction with the framing spectral index does not equate their
two minimized actions. A field/coordinate map is a separate obligation. -/
theorem coordinate_map_obligation {g : ℝ} (hg : 0 < g) :
    YMEP.NonlinearBoundary.boundaryAction g (2 * π / 3) / (8 * sqrt g) ≠
      YMEP.NormalDisk.energy (1 / 3) (YMEP.NormalDisk.extension (1 / 3) 1)
        (YMEP.NormalDisk.slope (1 / 3) 1) := by
  rw [YMEP.NonlinearBoundary.one_third_trace_cost hg, YMEP.NormalDisk.minimum_energy]
  norm_num

end YMEP.NonlinearConnection
