module

public import JSPPenrose.BoundaryDrift
public import JSPPenrose.HalfSpaceHopf
public import JSPPenrose.DriftStrongMaximum
public import JSPPenrose.HomogeneousGradientEquation

/-!
A homogeneous Neumann maximum at the original manifold boundary gives
an interior maximum for a smooth scalar subsolution with bounded drift.
The intrinsic strong maximum principle then gives global constancy.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryPoint

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem exists_compact_coordinate_neighborhood (center : BoundaryPoint M) :
    ∃ region : Set SpatialPoint, IsCompact region ∧ region.Nonempty ∧
      region ⊆ (extChartAt (𝓡∂ 3) center.val).target ∧
      region ∈ 𝓝[range (𝓡∂ 3)] ((extChartAt (𝓡∂ 3) center.val) center.val) := by
  let point := (extChartAt (𝓡∂ 3) center.val) center.val
  have hpoint : point ∈ range (𝓡∂ 3) :=
    extChartAt_target_subset_range center.val (mem_extChartAt_target (I := 𝓡∂ 3) center.val)
  obtain ⟨radius, hradius, hsubset⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) center.val)
  refine ⟨closedBall point (radius / 2) ∩ range (𝓡∂ 3),
    (isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range,
    ⟨point, mem_closedBall_self (by positivity), hpoint⟩, ?_, ?_⟩
  · intro other hother
    exact hsubset ⟨(closedBall_subset_ball (by linarith : radius / 2 < radius)) hother.1, hother.2⟩
  · apply Metric.mem_nhdsWithin_iff.mpr
    exact ⟨radius / 2, by positivity,
      fun other hother => ⟨ball_subset_closedBall hother.1, hother.2⟩⟩

end BoundaryPoint

namespace SmoothInitialData

theorem exists_interior_maximum_at_boundary_with_drift (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsubharmonic : ∀ point ∈ (𝓡∂ 3).interior M, 0 ≤ data.driftLaplacian vector function point)
    (center : BoundaryPoint M) (hmaximum : ∀ point, function point ≤ function center.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function center.val
      (data.boundaryUnitNormal.value center) = 0) :
    ∃ point ∈ (𝓡∂ 3).interior M, function point = function center.val := by
  let chart := extChartAt (𝓡∂ 3) center.val
  let metric := BoundaryPoint.metricInBoundaryCoordinates center data
  let coordinate := chart center.val
  let operatorDrift : SpatialPoint → SpatialPoint := fun point =>
    coordinateLaplacianDriftWithin metric chart.target point -
      BoundaryPoint.vectorInBoundaryCoordinates center vector point
  obtain ⟨region, hcompact, hnonempty, hregion, hneighborhood⟩ :=
    BoundaryPoint.exists_compact_coordinate_neighborhood center
  obtain ⟨ellipticity, hpositive, traceBound, driftBound, helliptic, htrace, hdrift⟩ :=
    BoundaryPoint.exists_elliptic_bounds_on_compact center data region hcompact hnonempty hregion
  obtain ⟨vectorBound, hvectorPositive, hvector⟩ :=
    BoundaryPoint.vectorInBoundaryCoordinates_bounded_on_compact center data vector bound
      hboundContinuous hbound region hcompact hnonempty hregion
  have hinterior {point : SpatialPoint} (hpoint : point ∈ region ∩ interior (range (𝓡∂ 3))) :
      point ∈ (interiorSmoothCoordinateChart center.val).chart.target :=
    BoundaryPoint.mem_interior_target center (hregion hpoint.1) hpoint.2
  have hfunction : ContDiffOn ℝ 2 (function ∘ chart.symm)
      (region ∩ interior (range (𝓡∂ 3))) := by
    intro point hpoint
    exact (((interiorSmoothCoordinateChart center.val).scalar_contDiffAt function hsmooth
      (hinterior hpoint)).of_le (by simp)).contDiffWithinAt
  have hcontinuous : ContinuousOn (function ∘ chart.symm) region :=
    (hsmooth.continuous.comp_continuousOn
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center.val).continuousOn).mono hregion
  have hoperator : ∀ point ∈ region ∩ interior (range (𝓡∂ 3)),
      Elliptic.nondivOperator (coordinatePrincipal metric) operatorDrift (fun _ => 0)
        (function ∘ chart.symm) point ≤ 0 := by
    intro point hpoint
    rw [BoundaryPoint.driftLaplacian_eq_boundaryOperator center data function hsmooth vector
      (hinterior hpoint)]
    apply neg_nonpos.mpr
    apply hsubharmonic
    apply interiorEuclideanChart_source_subset_interior center.val
    exact (interiorSmoothCoordinateChart center.val).chart.map_target (hinterior hpoint)
  have hcoordinate : coordinate 0 = 0 := BoundaryPoint.height_on_boundary center center
    (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hcoordinateMaximum : ∀ point ∈ region, (function ∘ chart.symm) point ≤
      (function ∘ chart.symm) coordinate := by
    intro point _
    simpa only [Function.comp_apply, coordinate, chart,
      extChartAt_to_inv] using hmaximum (chart.symm point)
  obtain ⟨point, hpoint, hequal⟩ := BoundaryModel.exists_interior_maximum_of_neumann
    hcoordinate hneighborhood (helliptic.mono inter_subset_left)
    (fun point hpoint => htrace point hpoint.1)
    (driftBound := driftBound + vectorBound)
    (fun point hpoint => (norm_sub_le _ _).trans
      (add_le_add (hdrift point hpoint.1) (hvector point hpoint.1)))
    hfunction hcontinuous hoperator hcoordinateMaximum
    (BoundaryPoint.hasFDerivWithinAt_scalar center function hsmooth
      (mem_extChartAt_target (I := 𝓡∂ 3) center.val))
    (BoundaryPoint.normalCoordinates_height_pos center data)
    ((BoundaryPoint.scalarDerivativeWithin_normal center data function).trans hneumann)
  refine ⟨chart.symm point, ?_, ?_⟩
  · apply interiorEuclideanChart_source_subset_interior center.val
    exact (interiorSmoothCoordinateChart center.val).chart.map_target (hinterior hpoint)
  · simpa only [Function.comp_apply, coordinate, chart, extChartAt_to_inv] using hequal

theorem strong_maximum_principle_at_boundary_with_drift [PreconnectedSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsubharmonic : ∀ point ∈ (𝓡∂ 3).interior M, 0 ≤ data.driftLaplacian vector function point)
    (center : BoundaryPoint M) (hmaximum : ∀ point, function point ≤ function center.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function center.val
      (data.boundaryUnitNormal.value center) = 0) :
    ∀ point, function point = function center.val := by
  obtain ⟨point, hpoint, hequal⟩ := data.exists_interior_maximum_at_boundary_with_drift
    function hsmooth vector bound hboundContinuous hbound hsubharmonic center hmaximum hneumann
  have hconstant := data.strong_maximum_principle_with_drift function hsmooth vector bound
    hboundContinuous hbound hsubharmonic point hpoint
    (fun other => by rw [hequal]; exact hmaximum other)
  exact fun other => (hconstant other).trans hequal

theorem strong_maximum_principle_with_neumann_at_maximum [PreconnectedSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsubharmonic : ∀ point ∈ (𝓡∂ 3).interior M, 0 ≤ data.driftLaplacian vector function point)
    (point : M) (hmaximum : ∀ other, function other ≤ function point)
    (hneumann : ∀ center : BoundaryPoint M, function center.val = function point →
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) = 0) :
    ∀ other, function other = function point := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint point with hinterior | hboundary
  · exact data.strong_maximum_principle_with_drift function hsmooth vector bound
      hboundContinuous hbound hsubharmonic point hinterior hmaximum
  · let center : BoundaryPoint M := ⟨point, hboundary⟩
    exact data.strong_maximum_principle_at_boundary_with_drift function hsmooth vector bound
      hboundContinuous hbound hsubharmonic center hmaximum (hneumann center rfl)

theorem strong_minimum_principle_with_neumann_at_minimum [PreconnectedSpace M]
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (hsuperharmonic : ∀ point ∈ (𝓡∂ 3).interior M, data.driftLaplacian vector function point ≤ 0)
    (point : M) (hminimum : ∀ other, function point ≤ function other)
    (hneumann : ∀ center : BoundaryPoint M, function center.val = function point →
      mvfderiv (I := 𝓡∂ 3) function center.val (data.boundaryUnitNormal.value center) = 0) :
    ∀ other, function other = function point := by
  have hnegative (other : M) : data.driftLaplacian vector (fun candidate => -function candidate) other =
      -data.driftLaplacian vector function other := by
    have hlap : data.laplacian (fun candidate => -function candidate) other =
        -data.laplacian function other := by
      simpa only [zero_add, neg_one_mul] using data.laplacian_affine function hsmooth 0 (-1) other
    simp only [driftLaplacian, hlap, mvfderiv_fun_neg, neg_apply]
    ring
  have hconstant := data.strong_maximum_principle_with_neumann_at_maximum
    (fun other => -function other) hsmooth.neg vector bound hboundContinuous hbound
    (fun other hother => by rw [hnegative]; exact neg_nonneg.mpr (hsuperharmonic other hother))
    point (fun other => neg_le_neg (hminimum other))
    (fun center hequal => by
      rw [mvfderiv_fun_neg, neg_apply, hneumann center (neg_injective hequal), neg_zero])
  exact fun other => neg_injective (hconstant other)

end SmoothInitialData

end

end JSPPenrose
