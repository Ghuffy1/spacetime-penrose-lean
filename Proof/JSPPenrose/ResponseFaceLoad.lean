import JSPPenrose.ResponseFaceBounds
import JSPPenrose.UpperDriftIntegration

/-! Identification of the square-integrable source of each response. No uniform square-integrability constant is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFaceLoadMeas : MeasurableSpace M := borel M
local instance ResponseFaceLoadBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NeumannReflection NonlinearEvans ManifoldMixedGraph.ArtificialDirichlet
open EllipticPdes.Embedding
variable {A} {e : SmoothCoordinateChart M} {a : ℝ} [ConnectedSpace M]

omit [ConnectedSpace M] [T2Space M] in
theorem ResponseFace.hit (f : A.ResponseFace e a) :
    closedBall (0:SpatialPoint) (a/4) ⊆ closedBall (0:SpatialPoint) (2*a) :=
  closedBall_subset_closedBall (by linarith [f.pos])

omit [ConnectedSpace M] [T2Space M] in
theorem ResponseFace.upper (f : A.ResponseFace e a) {x : SpatialPoint}
    (hx : x ∈ openUpperHalfBall 0 (0:SpatialPoint) (a/4)) :
    e.chart.symm x ∈ interior A.cut :=
  f.inside _ (closedBall_subset_closedBall (by linarith [f.pos]) (ball_subset_closedBall hx.1)) hx.2

theorem ResponseFace.source_mem (f : A.ResponseFace e a) (s : ℝ) (Z : A.Input) :
    MemLp (e.weightedSource data (A.responseSource s Z)) 2
      (volume.restrict (openUpperHalfBall 0 0 (a/4))) := by
  obtain ⟨h₀,h₁,_,_,_⟩ := physical_two_end_penalty_weights A.c A.b A.geom.disjoint
    A.r₁ A.r₂ A.β A.hβ A.geom.first_exterior A.geom.second_exterior A.geom.core
  let P := A.input s (A.scalar s Z).val Z.val.val
  obtain ⟨C,hC,bound⟩ := IntrinsicFixedProfileWithin.exists_scalarLoad_bound_on_interior
    (dataAt data s) A.cut A.compact A.uniqueMDiff P.prescribed P.function P.scale P.hscale
    P.homotopy P.delta P.capillarity P.epsilon P.penaltySize P.sourceWeight P.penaltyZero P.penaltyOne
    P.penalty Z.val.regular (A.solve_spec s (A.decode Z)).regular
    ((continuous_const.mul h₀.continuous).continuousOn) h₀.continuous.continuousOn
    h₁.continuous.continuousOn A.pen
  let V := openUpperHalfBall 0 (0:SpatialPoint) (a/4)
  have hv := (isOpen_openUpperHalfBall 0 (0:SpatialPoint) (a/4)).measurableSet
  have sub : V ⊆ closedBall (0:SpatialPoint) (2*a) := inter_subset_left.trans (ball_subset_closedBall.trans f.hit)
  have hvd := (e.volumeDensity_continuousOn data).mono f.target
  obtain ⟨D,bd⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hvd
  have hcont : ContinuousOn (e.weightedSource data (A.responseSource s Z)) V :=
    (hvd.mono sub).mul ((A.response_source_continuous s Z).comp
      (e.chart.continuousOn_symm.mono (sub.trans f.target)) (fun _ hx => f.upper hx))
  let : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr (measure_mono sub |>.trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  apply MemLp.of_bound (hcont.aestronglyMeasurable hv) (D*C)
  filter_upwards [ae_restrict_mem hv] with x hx
  change ‖e.volumeDensity data x * A.responseSource s Z (e.chart.symm x)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (bd x (sub hx)) (by rw [Real.norm_eq_abs];exact bound _ (f.upper hx))
    (norm_nonneg _) ((norm_nonneg _).trans (bd x (sub hx)))

theorem ResponseFace.drift (f : A.ResponseFace e a) (s : ℝ) (Z : A.Input) :
    let D := e.weightedDrift data (A.responseDrift s Z)
    let V := openUpperHalfBall 0 (0:SpatialPoint) (a/4)
    MemLp (interiorDriftDivergence D) 2 (volume.restrict V) ∧
    ∀ ψ : SpatialPoint → ℝ, IsTestFn V ψ →
      (∫ x in V, inner ℝ (D x) (_root_.gradient ψ x)) =
        -(∫ x in V, interiorDriftDivergence D x * ψ x) := by
  intro D V
  let P := A.input s (A.scalar s Z).val Z.val.val
  let d := dataAt data s
  let W := IntrinsicFixedProfileWithin.vectorLoad d A.cut P.prescribed P.function P.scale P.hscale P.homotopy
  let E := e.weightedDrift data W
  have reg := IntrinsicFixedProfileWithin.vectorLoad_contMDiffOn_one d A.cut A.uniqueMDiff
    P.prescribed P.function P.scale P.hscale P.homotopy Z.val.regular (A.solve_spec s (A.decode Z)).regular
  have hE : ∀ x ∈ closedBall (0:SpatialPoint) (a/4) ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 E (closedUpperHalfSpace 0) x := by
    intro x hx
    have hit := f.target (f.hit hx.1)
    exact (e.weightedDrift_contDiffWithinAt_of_inverse_mapsTo data (by norm_num : (1:ℕ∞ω) ≤ ∞)
      A.cut _ W f.map hit (reg _ (f.map ⟨hit,hx.2⟩))).mono_of_mem_nhdsWithin
      (face_target_nhds (e := e) hit)
  have same : EqOn E D V := by
    intro x hx
    have h : W (e.chart.symm x) = A.responseDrift s Z (e.chart.symm x) :=
      IntrinsicFixedProfileWithin.vectorLoad_eq_of_mem_interior d A.cut _ _ _ _ _ (f.upper hx)
    unfold E D SmoothCoordinateChart.weightedDrift
    rw [h]
  have hv : IsOpen V := isOpen_openUpperHalfBall _ _ _
  have diff : EqOn (interiorDriftDivergence E) (interiorDriftDivergence D) V := by
    intro x hx
    apply Finset.sum_congr rfl
    intro j _
    have ev : (fun y => E y j) =ᶠ[𝓝 x] (fun y => D y j) := by
      filter_upwards [hv.mem_nhds hx] with y hy
      exact congrArg (fun v : SpatialPoint => v j) (same hy)
    exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) ev.fderiv_eq
  obtain ⟨mem,parts⟩ := upper_coordinate_drift_integration 0 0 (a/4) E hE
  refine ⟨mem.ae_eq ((ae_restrict_mem hv.measurableSet).mono fun _ hx => diff hx),?_⟩
  intro ψ hψ
  apply Eq.trans _ ((parts ψ hψ).trans _)
  · apply setIntegral_congr_fun hv.measurableSet
    intro x hx
    simp only [same hx]
  · apply congrArg Neg.neg
    apply setIntegral_congr_fun hv.measurableSet
    intro x hx
    simp only [diff hx]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
