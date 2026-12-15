module

public import JSPPenrose.ConormalBoundaryTestLift
public import JSPPenrose.BoundaryChartIntegral

/-! The original surface load in a conormal chart carries the actual face-area density. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalLoadMeasurableSpace : MeasurableSpace M := borel M
local instance conormalLoadBorelSpace : BorelSpace M := ⟨rfl⟩

theorem face_mem_boundaryChart_target (patch : ConormalBoundaryPatch M)
    {coordinate : SurfacePoint}
    (hball : BoundaryModel.inclusion coordinate ∈ ball patch.base patch.radius) :
    coordinate ∈ (BoundaryPoint.chart patch.center).target := by
  have hsource := patch.closedBall_subset_source
    (closedBall_subset_closedBall patch.radius_le_outerRadius (ball_subset_closedBall hball))
  have hzero : BoundaryModel.inclusion coordinate (0 : SpatialIndex) = 0 :=
    BoundaryModel.inclusion_zero coordinate
  have htarget := patch.maps_halfSpace ⟨hsource, by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_eq hzero.symm⟩
  rw [patch.formula, BoundaryShear.shearMap_fix_interface 0 patch.coefficient _ hzero,
    extChartAt_target] at htarget
  change BoundaryModel.halfSpaceInclusion coordinate ∈
    (chartAt (EuclideanHalfSpace 3) patch.center.val).target
  have hraw := htarget.1
  change (𝓡∂ 3).symm (BoundaryModel.inclusion coordinate) ∈
    (chartAt (EuclideanHalfSpace 3) patch.center.val).target at hraw
  simpa only [modelWithCornersEuclideanHalfSpace_symm_apply_of_le
    (show 0 ≤ BoundaryModel.inclusion coordinate 0 from le_of_eq hzero.symm),
    BoundaryModel.halfSpaceInclusion] using hraw

theorem boundaryTestLift_eq_rawChart_on_boundary (patch : ConormalBoundaryPatch M)
    (test : SpatialPoint → ℝ) (hball : tsupport test ⊆ ball patch.base patch.radius)
    {point : M} (hboundary : point ∈ (𝓡∂ 3).boundary M)
    (hsource : point ∈ (extChartAt (𝓡∂ 3) patch.center.val).source) :
    patch.boundaryTestLift test point = test ((extChartAt (𝓡∂ 3) patch.center.val) point) := by
  let coordinate := (extChartAt (𝓡∂ 3) patch.center.val) point
  have hzero : coordinate (0 : SpatialIndex) = 0 := by
    exact BoundaryPoint.height_on_boundary patch.center ⟨point, hboundary⟩
      (by simpa only [extChartAt_source] using hsource)
  by_cases hdomain : point ∈ patch.coordinates.domain
  · have hinverseZero : (patch.change.symm coordinate) (0 : SpatialIndex) = 0 :=
      (patch.inverse_normal hdomain.2.1).trans hzero
    have hinverse : patch.change.symm coordinate = coordinate := by
      have hround := patch.change.right_inv hdomain.2.1
      rw [patch.formula,
        BoundaryShear.shearMap_fix_interface 0 patch.coefficient _ hinverseZero] at hround
      exact hround
    rw [patch.boundaryTestLift_eq_on_domain test hdomain]
    change test (patch.change.symm coordinate) = test coordinate
    rw [hinverse]
  · have htestZero : test coordinate = 0 := by
      by_contra hnonzero
      have hsmall := hball (subset_tsupport test hnonzero)
      have hchangeSource := patch.closedBall_subset_source
        (closedBall_subset_closedBall patch.radius_le_outerRadius (ball_subset_closedBall hsmall))
      have hfixed : patch.change coordinate = coordinate := by
        rw [patch.formula]
        exact BoundaryShear.shearMap_fix_interface 0 patch.coefficient coordinate hzero
      have hchangeTarget : coordinate ∈ patch.change.target := by
        simpa only [hfixed] using patch.change.map_source hchangeSource
      have hinverse : patch.change.symm coordinate = coordinate := by
        simpa only [hfixed] using patch.change.left_inv hchangeSource
      apply hdomain
      change point ∈ (extChartAt (𝓡∂ 3) patch.center.val).source ∩
        (extChartAt (𝓡∂ 3) patch.center.val) ⁻¹'
          (patch.change.target ∩ patch.change.symm ⁻¹' ball patch.base patch.radius)
      refine ⟨hsource, hchangeTarget, ?_⟩
      change patch.change.symm coordinate ∈ ball patch.base patch.radius
      rwa [hinverse]
    change patch.boundaryTestLift test point = test coordinate
    simp only [boundaryTestLift, indicator_of_notMem hdomain, htestZero]

def weightedBoundaryLoad (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (load : M → ℝ) : SpatialPoint → ℝ := fun point =>
  Real.sqrt (tangentialMetric (BoundaryPoint.metricInBoundaryCoordinates patch.center data point)).det *
    load ((extChartAt (𝓡∂ 3) patch.center.val).symm point)

theorem integral_load_boundaryTest (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (load : M → ℝ)
    (test : SpatialPoint → ℝ) (hsupport : HasCompactSupport test)
    (hball : tsupport test ⊆ ball patch.base patch.radius) :
    (∫ point in (𝓡∂ 3).boundary M,
      patch.boundaryTestLift test point * load point ∂data.surfaceAreaMeasure) =
      ∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          patch.weightedBoundaryLoad data load
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) := by
  have hsupportPatch : tsupport (patch.boundaryTestLift test) ⊆ patch.coordinates.domain := by
    intro point hp
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      patch.boundaryTestLift_tsupport_subset test hsupport hball hp
    exact patch.parametrization_mem_domain_of_mem_open_ball (hball hcoordinate.1) hcoordinate.2
  have hrestriction :
      (∫ point in (𝓡∂ 3).boundary M,
        patch.boundaryTestLift test point * load point ∂data.surfaceAreaMeasure) =
      ∫ point in (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) patch.center.val).source,
        patch.boundaryTestLift test point * load point ∂data.surfaceAreaMeasure := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).measurableSet inter_subset_left
    intro point hp
    have houtside : point ∉ tsupport (patch.boundaryTestLift test) := by
      intro hs
      exact hp.2 ⟨hp.1, (hsupportPatch hs).1⟩
    rw [image_eq_zero_of_notMem_tsupport houtside, zero_mul]
  have htarget (coordinate : SurfacePoint)
      (hvalue : test (BoundaryModel.inclusion coordinate) ≠ 0) :
      coordinate ∈ (BoundaryPoint.chart patch.center).target :=
    patch.face_mem_boundaryChart_target (hball (subset_tsupport test hvalue))
  calc
    _ = ∫ point in (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) patch.center.val).source,
        patch.boundaryTestLift test point * load point ∂data.surfaceAreaMeasure := hrestriction
    _ = ∫ point in (𝓡∂ 3).boundary M ∩ (extChartAt (𝓡∂ 3) patch.center.val).source,
        test ((extChartAt (𝓡∂ 3) patch.center.val) point) * load point ∂data.surfaceAreaMeasure := by
      apply setIntegral_congr_fun
        (((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).measurableSet.inter
          (isOpen_extChartAt_source patch.center.val).measurableSet)
      intro point hp
      change patch.boundaryTestLift test point * load point =
        test ((extChartAt (𝓡∂ 3) patch.center.val) point) * load point
      rw [patch.boundaryTestLift_eq_rawChart_on_boundary test hball hp.1 hp.2]
    _ = _ := BoundaryPoint.integral_boundaryChart_test patch.center data load test htarget

end

end JSPPenrose.ConormalBoundaryPatch
