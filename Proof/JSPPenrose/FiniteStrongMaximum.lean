module

public import JSPPenrose.FiniteCoordinateLaplacian
public import JSPPenrose.FiniteAffineScalar

/-!
The intrinsic strong maximum and minimum principles for twice continuously
differentiable scalar functions. The drift vector field has a continuous
scalar bound on its metric norm.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Filter Manifold Set Metric
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem eventually_eq_at_interior_maximum_with_drift_two (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsubharmonic : ∀ point ∈ (𝓡∂ 3).interior M, 0 ≤ data.driftLaplacian vector function point)
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point)
    (hmaximum : ∀ other, function other ≤ function point) :
    ∀ᶠ other in 𝓝 point, function other = function point := by
  let coordinateChart := interiorSmoothCoordinateChart point
  let coordinate := coordinateChart.chart point
  have hsource : point ∈ coordinateChart.chart.source :=
    mem_interiorSmoothCoordinateChart_source hpoint
  have htarget : coordinate ∈ coordinateChart.chart.target :=
    coordinateChart.chart.map_source hsource
  obtain ⟨radius, hradius, hball⟩ := Metric.isOpen_iff.mp
    coordinateChart.chart.open_target coordinate htarget
  have hhalf : 0 < radius / 2 := by positivity
  have hclosed : closedBall coordinate (radius / 2) ⊆ coordinateChart.chart.target :=
    (closedBall_subset_ball (by linarith : radius / 2 < radius)).trans hball
  have hopen : ball coordinate (radius / 2) ⊆ coordinateChart.chart.target :=
    ball_subset_closedBall.trans hclosed
  obtain ⟨ellipticity, hpositive, traceBound, driftBound, helliptic, htrace, hdrift⟩ :=
    coordinateChart.exists_elliptic_bounds_on_compact data
      (closedBall coordinate (radius / 2)) (isCompact_closedBall _ _)
      ⟨coordinate, mem_closedBall_self hhalf.le⟩ hclosed
  obtain ⟨vectorBound, hvectorBound, hvector⟩ :=
    coordinateChart.vectorInCoordinates_bounded_on_compact data vector bound
      hboundContinuous hbound (closedBall coordinate (radius / 2))
      (isCompact_closedBall _ _) ⟨coordinate, mem_closedBall_self hhalf.le⟩ hclosed
  let operatorDrift : SpatialPoint → SpatialPoint := fun other =>
    coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) other -
      coordinateChart.vectorInCoordinates vector other
  have hoperatorDrift : ∀ other ∈ ball coordinate (radius / 2),
      ‖operatorDrift other‖ ≤ driftBound + vectorBound := by
    intro other hother
    exact (norm_sub_le _ _).trans (add_le_add
      (hdrift other (ball_subset_closedBall hother))
      (hvector other (ball_subset_closedBall hother)))
  have hfunction : ContDiffOn ℝ 2 (function ∘ coordinateChart.chart.symm)
      (ball coordinate (radius / 2)) := by
    intro other hother
    exact ((coordinateChart.scalar_contDiffAt_two function hsmooth (hopen hother)).of_le
      (by simp)).contDiffWithinAt
  have hoperator : ∀ other ∈ ball coordinate (radius / 2),
      Elliptic.nondivOperator (coordinatePrincipal (coordinateChart.metricInCoordinates data))
        operatorDrift (fun _ => 0) (function ∘ coordinateChart.chart.symm) other ≤ 0 := by
    intro other hother
    dsimp only [operatorDrift]
    rw [coordinateChart.driftLaplacian_eq_ellipticOperator_two data function hsmooth vector (hopen hother)]
    apply neg_nonpos.mpr
    apply hsubharmonic
    apply interiorEuclideanChart_source_subset_interior point
    exact coordinateChart.chart.map_target (hopen hother)
  have hconstant := Elliptic.nondivOperator.strong_maximum_principle
    isOpen_ball (convex_ball coordinate (radius / 2)).isPreconnected
    (helliptic.mono ball_subset_closedBall)
    (fun other hother => htrace other (ball_subset_closedBall hother)) hoperatorDrift
    (C := 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    hfunction hoperator (mem_ball_self hhalf)
    (fun other _ => by
      simpa only [Function.comp_apply, coordinate, coordinateChart.chart.left_inv hsource]
        using hmaximum (coordinateChart.chart.symm other))
    (fun _ _ => by simp)
  have hcoordinateNeighborhood := (coordinateChart.chart.continuousAt hsource).preimage_mem_nhds
    (ball_mem_nhds coordinate hhalf)
  filter_upwards [coordinateChart.chart.open_source.mem_nhds hsource, hcoordinateNeighborhood]
    with other hother hotherCoordinate
  have hequal := hconstant (coordinateChart.chart other) hotherCoordinate
  simpa only [Function.comp_apply, coordinate, coordinateChart.chart.left_inv hother,
    coordinateChart.chart.left_inv hsource] using hequal

theorem strong_maximum_principle_with_drift_two [PreconnectedSpace M] (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsubharmonic : ∀ point ∈ (𝓡∂ 3).interior M, 0 ≤ data.driftLaplacian vector function point)
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point)
    (hmaximum : ∀ other, function other ≤ function point) :
    ∀ other, function other = function point := by
  let level : Set M := (𝓡∂ 3).interior M ∩ {other | function other = function point}
  have hopen : IsOpen level := by
    apply isOpen_iff_mem_nhds.mpr
    intro other hother
    have hlocal := data.eventually_eq_at_interior_maximum_with_drift_two function hsmooth
      vector bound hboundContinuous hbound hsubharmonic other hother.1
      (fun candidate => by rw [hother.2]; exact hmaximum candidate)
    have hinterior := ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hother.1
    filter_upwards [hinterior, hlocal] with candidate hcInterior hcEqual
    exact ⟨hcInterior, hcEqual.trans hother.2⟩
  have hclosed : IsClosed {other | function other = function point} :=
    isClosed_eq hsmooth.continuous continuous_const
  have hclosure : closure level ⊆ {other | function other = function point} :=
    closure_minimal inter_subset_right hclosed
  have hsubset : (𝓡∂ 3).interior M ⊆ level :=
    manifoldInterior_isPreconnected.subset_of_closure_inter_subset hopen
      ⟨point, hpoint, hpoint, rfl⟩ (fun _ hother => ⟨hother.2, hclosure hother.1⟩)
  intro other
  apply hsmooth.continuous.continuousAt.continuousWithinAt.eq_const_of_mem_closure
    (show other ∈ closure ((𝓡∂ 3).interior M) from by
      rw [manifoldInterior_dense.closure_eq]
      trivial)
  exact fun candidate hcandidate => (hsubset hcandidate).2

theorem strong_minimum_principle_with_drift_two [PreconnectedSpace M] (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsuperharmonic : ∀ point ∈ (𝓡∂ 3).interior M, data.driftLaplacian vector function point ≤ 0)
    (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point)
    (hminimum : ∀ other, function point ≤ function other) :
    ∀ other, function other = function point := by
  have hnegative (other : M) : data.driftLaplacian vector (fun candidate => -function candidate) other =
      -data.driftLaplacian vector function other := by
    have hlap : data.laplacian (fun candidate => -function candidate) other =
        -data.laplacian function other := by
      simpa only [zero_add, neg_one_mul] using data.laplacian_affine_two function hsmooth 0 (-1) other
    simp only [driftLaplacian, hlap, mvfderiv_fun_neg, neg_apply]
    ring
  have hconstant := data.strong_maximum_principle_with_drift_two
    (fun other => -function other) hsmooth.neg vector bound hboundContinuous hbound
    (fun other hother => by rw [hnegative]; exact neg_nonneg.mpr (hsuperharmonic other hother))
    point hpoint (fun other => neg_le_neg (hminimum other))
  exact fun other => neg_injective (hconstant other)

end

end JSPPenrose.SmoothInitialData
