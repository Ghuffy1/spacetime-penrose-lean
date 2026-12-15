import JSPPenrose.ScaledInteriorJet
import JSPPenrose.ReflectChartMatrix

/-! The geometry of an aligned Dirichlet chart and the principal coefficient seen from the closed side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFaceMeas : MeasurableSpace M := borel M
local instance ResponseFaceBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NeumannReflection ManifoldMixedGraph.ArtificialDirichlet IntrinsicFixedProfileWithin
open scoped Matrix.Norms.Elementwise

structure ResponseFace (e : SmoothCoordinateChart M) (a : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1
  target : closedBall (0:SpatialPoint) (2*a) ⊆ e.chart.target
  side : ∀ q ∈ e.chart.source, q ∈ interior A.cut ↔ 0 < e.chart q 0
  mixed : ∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) → ∀ y ∈ closedBall (0 : SpatialPoint) (2*a),
    y 0 = 0 → (e.metricInCoordinates data y)⁻¹ i j = 0

variable {A} {e : SmoothCoordinateChart M} {a : ℝ} (f : A.ResponseFace e a)
include f

omit [T2Space M] in
theorem ResponseFace.inside (x : SpatialPoint) (hx : x ∈ closedBall (0:SpatialPoint) (2*a))
    (hu : x ∈ upperHalfSpace 0) : e.chart.symm x ∈ interior A.cut := by
  apply (f.side _ (e.chart.map_target (f.target hx))).mpr
  rw [e.chart.right_inv (f.target hx)]
  exact hu

omit [T2Space M] in
theorem ResponseFace.zero (x : SpatialPoint) (hx : x ∈ closedBall (0:SpatialPoint) (2*a))
    (hz : x 0 = 0) : e.chart.symm x ∉ interior A.cut := by
  rw [f.side _ (e.chart.map_target (f.target hx)),e.chart.right_inv (f.target hx),hz]
  exact lt_irrefl _

theorem ResponseFace.map :
    MapsTo e.chart.symm (e.chart.target ∩ closedUpperHalfSpace 0) A.cut := by
  intro x hx
  have h := sphere_chart_closure_iff e (interior A.cut) f.side (e.chart.map_target hx.1)
  rw [A.denseInterior,e.chart.right_inv hx.1] at h
  exact h.mpr hx.2

omit f [T2Space M] in
theorem face_target_nhds {x : SpatialPoint} (hx : x ∈ e.chart.target) :
    e.chart.target ∩ closedUpperHalfSpace 0 ∈ 𝓝[closedUpperHalfSpace 0] x :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (e.chart.open_target.mem_nhds hx)) self_mem_nhdsWithin

omit f in
theorem compact_upper (r : ℝ) :
    IsCompact (closedBall (0:SpatialPoint) r ∩ closedUpperHalfSpace 0) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0:SpatialIndex)).continuous)

variable [ConnectedSpace M]

def faceMatrix (A : PreparedHolderProblem data) (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input) : TensorField :=
  e.weightedPrincipal data
    (principalTensor data A.cut Z.val.val (A.scalar s Z).val A.n A.positive)
    (IntrinsicFixedProfileWithin.conformalWeight data A.cut Z.val.val (A.scalar s Z).val A.n A.positive)

omit f in
theorem faceMatrix_eq (s : ℝ) (Z : A.Input) {x : SpatialPoint}
    (hx : e.chart.symm x ∈ interior A.cut) :
    A.faceMatrix e s Z x = A.responseMatrix e s Z x := by
  ext i j
  unfold faceMatrix responseMatrix SmoothCoordinateChart.weightedPrincipal
  rw [principalTensor_eq_of_mem_interior data A.cut _ _ _ _ hx,
      (fields_eq_of_mem_interior data A.cut _ _ _ _ hx).2.1]

theorem ResponseFace.matrix_cont (s : ℝ) (Z : A.Input) :
    ContinuousOn (A.faceMatrix e s Z) (closedBall (0:SpatialPoint) (2*a) ∩ closedUpperHalfSpace 0) := by
  let T := principalTensor data A.cut Z.val.val (A.scalar s Z).val A.n A.positive
  let W := IntrinsicFixedProfileWithin.conformalWeight data A.cut Z.val.val (A.scalar s Z).val A.n A.positive
  have hF := (A.solve_spec s (A.decode Z)).regular
  have ht := principalTensor_contMDiffOn_one data A.cut A.uniqueMDiff Z.val.val
    (A.scalar s Z).val A.n A.positive Z.val.regular hF
  have hw := (scalar_fields_contMDiffOn_one data A.cut A.uniqueMDiff Z.val.val
    (A.scalar s Z).val A.n A.positive Z.val.regular hF).1
  intro x hx
  have h := f.target hx.1
  have p := f.map ⟨h,hx.2⟩
  exact (e.weightedPrincipal_contDiffWithinAt_of_inverse_mapsTo data
    (by norm_num : (1:ℕ∞ω) ≤ ∞) A.cut _ T W h f.map (ht _ p) (hw _ p)).continuousWithinAt.mono
      (fun _ hy => ⟨f.target hy.1,hy.2⟩)

theorem ResponseFace.matrix_mixed (s : ℝ) (Z : A.Input) :
    ∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) →
      ∀ x ∈ closedBall (0:SpatialPoint) (a/4), x 0 = 0 → A.faceMatrix e s Z x i j = 0 := by
  intro i j hij x hx hz
  have hx' : x ∈ ball (0:SpatialPoint) (2*a) := closedBall_subset_ball (by linarith [f.pos]) hx
  have ht := f.target (ball_subset_closedBall hx')
  have h : x ∈ closedUpperHalfSpace 0 := le_of_eq hz.symm
  have mem : e.chart.symm ⁻¹' A.cut ∈ 𝓝[closedUpperHalfSpace 0] x :=
    mem_of_superset (face_target_nhds (e := e) ht) f.map
  apply e.within_principal_mixed_zero_of_trace data 0 0 (2*a) A.cut Z.val.val
    (A.scalar s Z).val A.n A.positive ht hx' hz mem
    (((A.scalar s Z).regular _ (f.map ⟨ht,h⟩)).mdifferentiableWithinAt one_ne_zero)
    (fun y hy hzero => (A.solve_spec s (A.decode Z)).off _ (f.zero y (ball_subset_closedBall hy) hzero))
  · intro k hk
    exact ⟨f.mixed k 0 (by simp [hk]) x (ball_subset_closedBall hx') hz,
      f.mixed 0 k (by simp [hk]) x (ball_subset_closedBall hx') hz⟩
  exact hij

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
