import proofs.mesh_framed_cycle
import YMEP.GeometricNormalConnection
import YMEP.NormalEndpoint

/-!
# The actual companion-mesh normal connection

RSSET: Bergou et al., Discrete Elastic Rods, §§4.1–4.2,
https://www.cs.columbia.edu/cg/pdfs/143-rods.pdf . Transport the adapted
normal pair, arclength rescaling and polygonal parallel rotations only.
The frame is MeshFramedCycle's actual basal-edge construction, imported
from its audited minimal source port, not a new unspecified frame.
-/

namespace YMEP.CompanionFrame

open Real Finset MeshFramedCycle
open scoped Matrix Topology

noncomputable def bishopSecond (i : Fin 6) : Vec :=
  ![tangent i 1, -tangent i 0, 0]

/-- Oriented second normal, with the actual T×N sign. -/
noncomputable def second (i : Fin 6) (n : ℤ) (t : ℝ) : Vec :=
  ![tangent i 1 * cos (rate i n * t),
    -tangent i 0 * cos (rate i n * t), -sin (rate i n * t)]

theorem second_eq_cross (i : Fin 6) (n : ℤ) (t : ℝ) :
    second i n t = crossProduct (tangent i) (normalField i n t) := by
  ext j
  fin_cases j <;> simp [second, normalField, cross_apply, tangent_planar]
  linear_combination sin (rate i n * t) * tangent_xy i

theorem normal_rotation (i : Fin 6) (n : ℤ) (t : ℝ) :
    normalField i n t = cos (rate i n * t) • vertical + sin (rate i n * t) • bishopSecond i := by
  ext j
  fin_cases j <;> simp [normalField, vertical, bishopSecond] <;> ring

theorem second_unit (i : Fin 6) (n : ℤ) (t : ℝ) :
    dotProduct (second i n t) (second i n t) = 1 := by
  have he : dotProduct (second i n t) (second i n t) =
      ((tangent i 0) ^ 2 + (tangent i 1) ^ 2) * cos (rate i n * t) ^ 2 +
        sin (rate i n * t) ^ 2 := by simp [second]; ring
  rw [he, tangent_xy, one_mul, cos_sq_add_sin_sq]

theorem normal_second_orthogonal (i : Fin 6) (n : ℤ) (t : ℝ) :
    dotProduct (normalField i n t) (second i n t) = 0 := by
  have he : dotProduct (normalField i n t) (second i n t) =
      ((tangent i 0) ^ 2 + (tangent i 1) ^ 2 - 1) *
        sin (rate i n * t) * cos (rate i n * t) := by
    simp [normalField, second]
    ring
  rw [he, tangent_xy]
  ring

theorem normal_derivative_rate (i : Fin 6) (n : ℤ) (t : ℝ) :
    normalDerivative i n t = rate i n • second i n t := by
  ext j
  fin_cases j <;> simp [normalDerivative, second] <;> ring

theorem second_hasDeriv (i : Fin 6) (n : ℤ) (t : ℝ) :
    HasDerivAt (second i n) (-rate i n • normalField i n t) t := by
  have hθ : HasDerivAt (fun s : ℝ => rate i n * s) (rate i n) t := by
    simpa using (hasDerivAt_id t).const_mul (rate i n)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert hθ.cos.const_mul (tangent i 1) using 1 <;>
      first | rfl | (simp [normalField]; ring)
  · convert hθ.cos.const_mul (-tangent i 0) using 1 <;>
      first | rfl | (simp [normalField]; ring)
  · convert hθ.sin.neg using 1 <;> first | rfl | (simp [normalField]; ring)

theorem euclidean_inner (u v : Vec) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dotProduct u v := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

noncomputable def frame (i : Fin 6) (n : ℤ) (t : ℝ) (j : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (if j = 0 then normalField i n t else second i n t)

noncomputable def frameDerivative (i : Fin 6) (n : ℤ) (t : ℝ) (j : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (if j = 0 then normalDerivative i n t else -rate i n • normalField i n t)

theorem frame_orthonormal (i : Fin 6) (n : ℤ) (t : ℝ) : Orthonormal ℝ (frame i n t) := by
  apply orthonormal_iff_ite.mpr
  intro j k
  fin_cases j <;> fin_cases k <;> simp only [frame, Fin.isValue, ↓reduceIte, euclidean_inner]
  · exact normal_unit i n t
  · exact normal_second_orthogonal i n t
  · rw [dotProduct_comm]
    exact normal_second_orthogonal i n t
  · exact second_unit i n t

theorem toLp_hasDeriv {u : ℝ → Vec} {v : Vec} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s => WithLp.toLp 2 (u s)) (WithLp.toLp 2 v) t := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem frame_hasDeriv (i : Fin 6) (n : ℤ) (t : ℝ) (j : Fin 2) :
    HasDerivAt (fun s => frame i n s j) (frameDerivative i n t j) t := by
  fin_cases j
  · simpa [frame, frameDerivative] using toLp_hasDeriv (normal_hasDerivAt i n t)
  · simpa [frame, frameDerivative] using toLp_hasDeriv (second_hasDeriv i n t)

/-- The EP oriented connection is the companion's actual twist density. -/
theorem parameter_connection (i : Fin 6) (n : ℤ) (t : ℝ) :
    YMEP.GeometricNormalConnection.connection (frame i n t) (frameDerivative i n t) 1 0 = rate i n := by
  unfold YMEP.GeometricNormalConnection.connection
  simp only [frame, frameDerivative, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, euclidean_inner]
  rw [second_eq_cross]
  simpa only [twistDensity, (normal_hasDerivAt i n t).deriv] using twistDensity_eq_rate i n t

noncomputable def physicalFrame (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 3) := frame i n (s / ℓ)
noncomputable def physicalDerivative (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s : ℝ) (j : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  (1 / ℓ) • frameDerivative i n (s / ℓ) j

noncomputable def omega (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s : ℝ) : ℝ :=
  YMEP.GeometricNormalConnection.connection (physicalFrame ℓ i n s)
    (physicalDerivative ℓ i n s) 1 0

theorem physical_frame_hasDeriv (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s : ℝ) (j : Fin 2) :
    HasDerivAt (fun x => physicalFrame ℓ i n x j) (physicalDerivative ℓ i n s j) s := by
  have harg : HasDerivAt (fun x : ℝ => x / ℓ) (1 / ℓ) s := (hasDerivAt_id s).div_const ℓ
  fin_cases j
  · have h := toLp_hasDeriv ((normal_hasDerivAt i n (s / ℓ)).scomp s harg)
    convert h using 1
    · funext y
      simp [physicalFrame,frame]
    · ext q
      simp [physicalDerivative,frameDerivative]
  · have h := toLp_hasDeriv ((second_hasDeriv i n (s / ℓ)).scomp s harg)
    convert h using 1
    · funext y
      simp [physicalFrame,frame]
    · ext q
      simp [physicalDerivative,frameDerivative]


theorem physical_connection (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s : ℝ) :
    omega ℓ i n s = rate i n / ℓ := by
  unfold omega physicalFrame physicalDerivative YMEP.GeometricNormalConnection.connection
  rw [real_inner_smul_right]
  change 1 / ℓ * YMEP.GeometricNormalConnection.connection (frame i n (s / ℓ))
    (frameDerivative i n (s / ℓ)) 1 0 = _
  rw [parameter_connection]
  ring

/-- Physical arclength yields a dimensionless edge increment. -/
theorem edge_increment {ℓ : ℝ} (hℓ : ℓ ≠ 0) (i : Fin 6) (n : ℤ) :
    (∫ s in (0 : ℝ)..ℓ, omega ℓ i n s) = rate i n := by
  simp_rw [physical_connection]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem cycle_increment {ℓ : ℝ} (hℓ : ℓ ≠ 0) (n : ℤ) :
    (∑ i : Fin 6, ∫ s in (0 : ℝ)..ℓ, omega ℓ i n s) = 2 * π * (n : ℝ) := by
  simp_rw [edge_increment hℓ]
  simp [rate]

/-- Actual material orientation in the edge's Bishop normal pair. -/
noncomputable def normalPhase (i : Fin 6) (n : ℤ) (t : ℝ) : ℂ :=
  ((dotProduct vertical (normalField i n t) : ℝ) : ℂ) +
    Complex.I * ((dotProduct (bishopSecond i) (normalField i n t) : ℝ) : ℂ)

theorem normal_phase (i : Fin 6) (n : ℤ) (t : ℝ) :
    normalPhase i n t = YMEP.NormalEndpoint.phase (rate i n * t) := by
  have hn : dotProduct (bishopSecond i) (normalField i n t) = sin (rate i n * t) := by
    have he : dotProduct (bishopSecond i) (normalField i n t) =
        ((tangent i 0) ^ 2 + (tangent i 1) ^ 2) * sin (rate i n * t) := by
      simp [bishopSecond, normalField]
      ring
    rw [he, tangent_xy, one_mul]
  rw [normalPhase, hn]
  rw [YMEP.NormalEndpoint.phase, Complex.exp_ofReal_mul_I]
  simp [vertical, normalField]
  ring

/-- The actual frame's derivatives stay in the normal plane on an open
straight edge. This statement makes no derivative claim at a vertex. -/
theorem physical_derivative_pair (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s : ℝ) :
    physicalDerivative ℓ i n s 0 = (rate i n / ℓ) • physicalFrame ℓ i n s 1 ∧
    physicalDerivative ℓ i n s 1 = (-rate i n / ℓ) • physicalFrame ℓ i n s 0 := by
  constructor <;> ext q <;> fin_cases q <;>
    simp [physicalDerivative, physicalFrame, frameDerivative, frame,
      normalDerivative, normalField, second] <;> ring

/-- The normal section's genuine derivative has the actual connection. -/
theorem section_hasDeriv {c d : ℝ → ℝ} {dc dd s : ℝ} (ℓ : ℝ) (i : Fin 6) (n : ℤ)
    (hc : HasDerivAt c dc s) (hd : HasDerivAt d dd s) :
    HasDerivAt (fun x => YMEP.GeometricNormalConnection.frameField
      (physicalFrame ℓ i n x) ![c x,d x])
      (YMEP.GeometricNormalConnection.velocity (physicalFrame ℓ i n s)
        (physicalDerivative ℓ i n s) ![c s,d s] ![dc,dd]) s := by
  apply YMEP.GeometricNormalConnection.section_hasDeriv
  · exact physical_frame_hasDeriv ℓ i n s
  · intro j
    fin_cases j
    · exact hc
    · exact hd

theorem section_velocity (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s c d dc dd : ℝ) :
    YMEP.GeometricNormalConnection.velocity (physicalFrame ℓ i n s)
      (physicalDerivative ℓ i n s) ![c,d] ![dc,dd] =
        (dc - rate i n / ℓ * d) • physicalFrame ℓ i n s 0 +
        (dd + rate i n / ℓ * c) • physicalFrame ℓ i n s 1 := by
  obtain ⟨h0,h1⟩ := physical_derivative_pair ℓ i n s
  simp only [YMEP.GeometricNormalConnection.velocity, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  module

/-- Exact real/complex kinetic identification on the actual companion
normal plane, with its physically rescaled rate. -/
theorem section_kinetic (ℓ : ℝ) (i : Fin 6) (n : ℤ) (s c d dc dd : ℝ) :
    ‖YMEP.GeometricNormalConnection.velocity (physicalFrame ℓ i n s)
      (physicalDerivative ℓ i n s) ![c,d] ![dc,dd]‖ ^ 2 =
      Complex.normSq (((dc : ℂ) + Complex.I * (dd : ℂ)) +
        Complex.I * (rate i n / ℓ : ℝ) * ((c : ℂ) + Complex.I * (d : ℂ))) := by
  rw [section_velocity, YMEP.KinkZeroMode.covariant_pair]
  rw [← real_inner_self_eq_norm_sq]
  have hee := orthonormal_iff_ite.mp (frame_orthonormal i n (s / ℓ))
  simp only [physicalFrame, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, hee]
  norm_num
  ring

/-- Specialize the already derived finite-width coefficient to the actual
connection; the normal kinetic/promoted-profile class remains explicit. -/
theorem finite_width_coefficient {g : ℝ} (hg : 0 < g) (ℓ : ℝ) (i : Fin 6) (n : ℤ)
    (s X χ dχ : ℝ) :
    (∫ x : ℝ, YMEP.KinkModuli.kineticDensity g X χ 0 dχ (omega ℓ i n s) x) =
      4 * g * sqrt g * (dχ + rate i n / ℓ) ^ 2 := by
  rw [YMEP.NormalEndpoint.endpoint_kinetic_coefficient hg, physical_connection]

noncomputable def cornerCos (i j : Fin 6) : ℝ :=
  tangent i 0 * tangent j 0 + tangent i 1 * tangent j 1
noncomputable def cornerSin (i j : Fin 6) : ℝ :=
  tangent i 0 * tangent j 1 - tangent i 1 * tangent j 0

/-- The planar rotation mapping actual adjacent tangents. Its axis is the
vertical curvature binormal. No smooth corner derivative is introduced. -/
noncomputable def corner (i j : Fin 6) (v : Vec) : Vec :=
  ![cornerCos i j * v 0 - cornerSin i j * v 1,
    cornerSin i j * v 0 + cornerCos i j * v 1, v 2]

theorem corner_vertical (i j : Fin 6) : corner i j vertical = vertical := by
  ext k
  fin_cases k <;> simp [corner,vertical]

theorem corner_tangent (i j : Fin 6) : corner i j (tangent i) = tangent j := by
  ext k
  fin_cases k
  · change cornerCos i j * tangent i 0 - cornerSin i j * tangent i 1 = tangent j 0
    dsimp [cornerCos,cornerSin]
    linear_combination tangent j 0 * tangent_xy i
  · change cornerSin i j * tangent i 0 + cornerCos i j * tangent i 1 = tangent j 1
    dsimp [cornerCos,cornerSin]
    linear_combination tangent j 1 * tangent_xy i
  · exact (tangent_planar i).trans (tangent_planar j).symm

theorem corner_bishopSecond (i j : Fin 6) : corner i j (bishopSecond i) = bishopSecond j := by
  ext k
  fin_cases k
  · change cornerCos i j * tangent i 1 - cornerSin i j * (-tangent i 0) = tangent j 1
    dsimp [cornerCos,cornerSin]
    linear_combination tangent j 1 * tangent_xy i
  · change cornerSin i j * tangent i 1 + cornerCos i j * (-tangent i 0) = -tangent j 0
    dsimp [cornerCos,cornerSin]
    linear_combination -tangent j 0 * tangent_xy i
  · simp [corner,bishopSecond]

/-- The actual hexagon has a non-antipodal positive sixty-degree turn at
every vertex, including its closing vertex. -/
theorem corner_coefficients (i : Fin 6) :
    cornerCos i (i+1) = 1/2 ∧ cornerSin i (i+1) = sqrt 3 / 2 := by
  fin_cases i <;> norm_num [cornerCos,cornerSin,tangent,MeshFramedCycle.vertex,
    MeshHexWinding.vertexIndex,MeshABShell.site] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]

theorem second_at_zero (i : Fin 6) (n : ℤ) : second i n 0 = bishopSecond i := by
  simp [second,bishopSecond]

theorem second_at_one (i : Fin 6) (n : ℤ) : second i n 1 = bishopSecond i := by
  rw [second_eq_cross, normal_at_one]
  ext k
  fin_cases k <;> simp [cross_apply,vertical,bishopSecond]

/-- The companion's ambient-continuous endpoint normals also satisfy
parallel-transport gluing of the full material pair at each corner. -/
theorem corner_frame_glues (i : Fin 6) (n : ℤ) :
    corner i (i+1) (normalField i n 1) = normalField (i+1) n 0 ∧
    corner i (i+1) (second i n 1) = second (i+1) n 0 := by
  constructor
  · rw [normal_at_one,normal_at_zero,corner_vertical]
  · rw [second_at_one,second_at_zero,corner_bishopSecond]

/-- Complex coefficients have no extra vertex phase under this actual
parallel rotation. All geometric tangent turning is retained in corner. -/
theorem corner_section_glues (i : Fin 6) (n : ℤ) (c d : ℝ) :
    corner i (i+1) (c • normalField i n 1 + d • second i n 1) =
      c • normalField (i+1) n 0 + d • second (i+1) n 0 := by
  have he : ∀ (u v : Vec), corner i (i+1) (c • u + d • v) =
      c • corner i (i+1) u + d • corner i (i+1) v := by
    intro u v
    ext k
    fin_cases k <;> simp [corner] <;> ring
  rw [he,(corner_frame_glues i n).1,(corner_frame_glues i n).2]

/-- For the actual frame the phase holonomy is trivial, while the lifted
connection increment retains its integer framing. -/
theorem cycle_phase_holonomy {ℓ : ℝ} (hℓ : ℓ ≠ 0) (n : ℤ) :
    YMEP.NormalEndpoint.phase (-(∑ i : Fin 6, ∫ s in (0 : ℝ)..ℓ, omega ℓ i n s)) = 1 := by
  rw [cycle_increment hℓ]
  unfold YMEP.NormalEndpoint.phase
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-n,?_⟩
  push_cast
  ring

/-- Vertex transport preserves the actual Euclidean metric. -/
theorem corner_preserves_dot (i : Fin 6) (u v : Vec) :
    dotProduct (corner i (i+1) u) (corner i (i+1) v) = dotProduct u v := by
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [corner,(corner_coefficients i).1,(corner_coefficients i).2,Matrix.vec3_dotProduct]
  ring_nf
  rw [hr]
  ring

/-- Push the existing finite-width profile onto the actual companion
normal and tangent, with no transverse-core approximation. -/
noncomputable def actualWall (i : Fin 6) (n : ℤ) (g X x t : ℝ) : Vec :=
  YMEP.KinkModuli.radial g X x • normalField i n t -
    tanh ((x - X) / sqrt g) • tangent i

theorem actual_wall_identification (i : Fin 6) (n : ℤ) (g X x t : ℝ) :
    actualWall i n g X x t =
      YMEP.KinkModuli.wallNormal g X (rate i n * t) x 0 • vertical +
      YMEP.KinkModuli.wallNormal g X (rate i n * t) x 1 • bishopSecond i +
      YMEP.KinkModuli.wallNormal g X (rate i n * t) x 2 • tangent i := by
  rw [actualWall,normal_rotation]
  change YMEP.KinkModuli.radial g X x •
      (cos (rate i n * t) • vertical + sin (rate i n * t) • bishopSecond i) -
      tanh ((x-X)/sqrt g) • tangent i =
    (YMEP.KinkModuli.radial g X x * cos (rate i n * t)) • vertical +
    (YMEP.KinkModuli.radial g X x * sin (rate i n * t)) • bishopSecond i +
    (-tanh ((x-X)/sqrt g)) • tangent i
  module

theorem actual_wall_unit (i : Fin 6) (n : ℤ) (g X x t : ℝ) :
    dotProduct (actualWall i n g X x t) (actualWall i n g X x t) = 1 := by
  have hNT : dotProduct (normalField i n t) (tangent i) = 0 := by
    rw [dotProduct_comm]
    exact normal_perpendicular i n t
  simp only [actualWall,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    normal_unit,tangent_unit,normal_perpendicular,hNT]
  simpa [YMEP.KinkModuli.radial,pow_two] using
    YMEP.KinkDarboux.sech_tanh_identity ((x-X)/sqrt g)

/-- The nonzero-radius EP endpoint field has exactly the phase of the
actual companion normal in its Bishop pair. -/
theorem wall_phase_matches_mesh (i : Fin 6) (n : ℤ) (g X x t : ℝ) :
    (((YMEP.KinkModuli.wallNormal g X (rate i n * t) x 0 : ℝ) : ℂ) +
      Complex.I * ((YMEP.KinkModuli.wallNormal g X (rate i n * t) x 1 : ℝ) : ℂ)) /
        (YMEP.KinkModuli.radial g X x : ℂ) = normalPhase i n t := by
  rw [YMEP.NormalEndpoint.wall_unit_phase,normal_phase]

/-- The sphere-profile vector retains its tangent component away from the
wall centre. It is not called a normal-plane vector there. -/
theorem actual_wall_tangent (i : Fin 6) (n : ℤ) (g X x t : ℝ) :
    dotProduct (tangent i) (actualWall i n g X x t) = -tanh ((x-X)/sqrt g) := by
  simp [actualWall,dotProduct_sub,dotProduct_smul,normal_perpendicular,tangent_unit]

theorem actual_wall_normal_projection (i : Fin 6) (n : ℤ) (g X x t : ℝ) :
    actualWall i n g X x t - dotProduct (tangent i) (actualWall i n g X x t) • tangent i =
      YMEP.KinkModuli.radial g X x • normalField i n t := by
  rw [actual_wall_tangent]
  unfold actualWall
  module

/-- The full sphere profile obeys transported corner gluing. This is a
piecewise adapted-frame statement, not ambient continuity of its tangent. -/
theorem actual_wall_corner (i : Fin 6) (n : ℤ) (g X x : ℝ) :
    corner i (i+1) (actualWall i n g X x 1) = actualWall (i+1) n g X x 0 := by
  have he : ∀ (u v : Vec) (c d : ℝ), corner i (i+1) (c • u - d • v) =
      c • corner i (i+1) u - d • corner i (i+1) v := by
    intro u v c d
    ext k
    fin_cases k <;> simp [corner] <;> ring
  unfold actualWall
  rw [he,(corner_frame_glues i n).1,corner_tangent]

/-- At fixed transverse centre the actual sphere-profile derivative is
its radial factor times the actual edge-frame derivative. -/
theorem actual_wall_hasDeriv (ℓ : ℝ) (i : Fin 6) (n : ℤ) (g X x s : ℝ) :
    HasDerivAt (fun y => WithLp.toLp 2 (actualWall i n g X x (y / ℓ)))
      (YMEP.KinkModuli.radial g X x • physicalDerivative ℓ i n s 0) s := by
  have he : (fun y => WithLp.toLp 2 (actualWall i n g X x (y / ℓ))) =
      (fun y => YMEP.KinkModuli.radial g X x • physicalFrame ℓ i n y 0 -
        tanh ((x-X)/sqrt g) • WithLp.toLp 2 (tangent i)) := by
    funext y
    ext q
    simp [actualWall,physicalFrame,frame]
  rw [he]
  exact ((physical_frame_hasDeriv ℓ i n s 0).const_smul (YMEP.KinkModuli.radial g X x)).sub_const _

theorem actual_wall_derivative_norm (ℓ : ℝ) (i : Fin 6) (n : ℤ) (g X x s : ℝ) :
    ‖YMEP.KinkModuli.radial g X x • physicalDerivative ℓ i n s 0‖ ^ 2 =
      YMEP.KinkModuli.radial g X x ^ 2 * (rate i n / ℓ) ^ 2 := by
  have hu : ‖physicalFrame ℓ i n s 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (orthonormal_iff_ite.mp (frame_orthonormal i n (s / ℓ))) 1 1
  rw [(physical_derivative_pair ℓ i n s).1,smul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu,mul_one]
  ring

/-- Direct transverse integration of the actual pulled-back field's
kinetic term in the existing 2g normal kinetic class. -/
theorem actual_wall_integrated_kinetic {g : ℝ} (hg : 0 < g) (ℓ : ℝ) (i : Fin 6) (n : ℤ)
    (X s : ℝ) :
    (∫ x : ℝ, 2 * g * ‖YMEP.KinkModuli.radial g X x • physicalDerivative ℓ i n s 0‖ ^ 2) =
      4 * g * sqrt g * (rate i n / ℓ) ^ 2 := by
  simp_rw [actual_wall_derivative_norm]
  rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_mul_const,
    YMEP.KinkModuli.radial_sq_integral hg]
  ring

end YMEP.CompanionFrame
