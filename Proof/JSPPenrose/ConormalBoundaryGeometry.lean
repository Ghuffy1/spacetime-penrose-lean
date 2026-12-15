module

public import JSPPenrose.ConormalBoundaryTestLift
public import JSPPenrose.GlobalScalarC2Limit
public import JSPPenrose.ShearedInteriorChart
public import JSPPenrose.BoundaryScalarFlux
public import JSPPenrose.LocalCoordinateVolumeDensity

/-!
The actual sheared boundary coordinates agree with the associated
interior chart on its strict upper region. The normal face maps into
the physical manifold boundary. These identities supply the geometric
input for subsequent bulk-volume and variational transport.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def interiorCoordinateChart (patch : ConormalBoundaryPatch M) : SmoothCoordinateChart M :=
  (interiorSmoothCoordinateChart patch.center.val).changeCoordinates
    patch.change patch.forward_smooth patch.inverse_smooth

def openCoordinateRegion (patch : ConormalBoundaryPatch M) : Set SpatialPoint :=
  ball patch.base patch.radius ∩ range (𝓡∂ 3)

theorem interiorCoordinateChart_coordinate (patch : ConormalBoundaryPatch M) :
    (patch.interiorCoordinateChart.chart : M → SpatialPoint) = patch.coordinates.coordinate := rfl

theorem interiorCoordinateChart_inverse (patch : ConormalBoundaryPatch M) :
    (patch.interiorCoordinateChart.chart.symm : SpatialPoint → M) =
      patch.coordinates.parametrization := rfl

def regularityMetric (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) : TensorField :=
  BoundaryShear.pulledBackMetric 0 patch.coefficient
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data)

theorem regularityMetric_continuousOn (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {radius : ℝ} (hradius : radius ≤ patch.outerRadius) :
    ContinuousOn (patch.regularityMetric data)
      (closedBall patch.base radius ∩ NeumannReflection.closedUpperHalfSpace (0 : SpatialIndex)) := by
  intro point hpoint
  have hsource := patch.closedBall_subset_source (closedBall_subset_closedBall hradius hpoint.1)
  have hregular := (patch.coefficient_smooth point hsource).contDiffAt
    (patch.change.open_source.mem_nhds hsource)
  have htarget : BoundaryShear.shearMap 0 patch.coefficient point ∈
      (extChartAt (𝓡∂ 3) patch.center.val).target := by
    rw [← patch.formula]
    apply patch.maps_halfSpace
    refine ⟨hsource, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  apply (BoundaryPoint.pulledBackBoundaryMetric_contDiffWithinAt patch.center data
    patch.coefficient patch.coefficient_normal hregular htarget).continuousWithinAt.mono
  intro other hother
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact hother.2

theorem regularityMetric_posDef (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {radius : ℝ} (hradius : radius ≤ patch.outerRadius) {point : SpatialPoint}
    (hpoint : point ∈ closedBall patch.base radius ∩ NeumannReflection.closedUpperHalfSpace (0 : SpatialIndex)) :
    (patch.regularityMetric data point).PosDef := by
  have hsource := patch.closedBall_subset_source (closedBall_subset_closedBall hradius hpoint.1)
  have hregular := (patch.coefficient_smooth point hsource).contDiffAt
    (patch.change.open_source.mem_nhds hsource)
  have htarget : BoundaryShear.shearMap 0 patch.coefficient point ∈
      (extChartAt (𝓡∂ 3) patch.center.val).target := by
    rw [← patch.formula]
    apply patch.maps_halfSpace
    refine ⟨hsource, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  exact BoundaryPoint.pulledBackBoundaryMetric_posDef patch.center data patch.coefficient htarget
    (BoundaryShear.shearDerivative_injective_of_chart patch.coefficient patch.change patch.formula
      patch.forward_smooth patch.inverse_smooth hsource (hregular.differentiableAt (by simp)))

theorem coordinate_image_domain (patch : ConormalBoundaryPatch M) :
    patch.coordinates.coordinate '' patch.coordinates.domain = patch.openCoordinateRegion := by
  ext point
  constructor
  · rintro ⟨original, horiginal, rfl⟩
    refine ⟨?_, (patch.coordinates.coordinate_mapsTo horiginal).2⟩
    exact horiginal.2.2
  · intro hpoint
    have hdomain := patch.parametrization_mem_domain_of_mem_open_ball hpoint.1 hpoint.2
    exact ⟨patch.coordinates.parametrization point, hdomain,
      patch.coordinates.coordinate_parametrization point ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩⟩

theorem parametrization_image_openCoordinateRegion (patch : ConormalBoundaryPatch M) :
    patch.coordinates.parametrization '' patch.openCoordinateRegion = patch.coordinates.domain := by
  ext point
  constructor
  · rintro ⟨coordinate, hcoordinate, rfl⟩
    exact patch.parametrization_mem_domain_of_mem_open_ball hcoordinate.1 hcoordinate.2
  · intro hpoint
    have hcoordinate : patch.coordinates.coordinate point ∈ patch.openCoordinateRegion := by
      rw [← patch.coordinate_image_domain]
      exact mem_image_of_mem _ hpoint
    exact ⟨patch.coordinates.coordinate point, hcoordinate,
      patch.coordinates.parametrization_coordinate point hpoint⟩

theorem interiorCoordinateChart_source_subset_interior (patch : ConormalBoundaryPatch M) :
    patch.interiorCoordinateChart.chart.source ⊆ (𝓡∂ 3).interior M := by
  intro point hpoint
  apply interiorEuclideanChart_source_subset_interior patch.center.val
  exact hpoint.1

theorem interiorCoordinateChart_source_inter_domain (patch : ConormalBoundaryPatch M) :
    patch.interiorCoordinateChart.chart.source ∩ patch.coordinates.domain =
      patch.coordinates.domain ∩ (𝓡∂ 3).interior M := by
  ext point
  constructor
  · intro hpoint
    exact ⟨hpoint.2, patch.interiorCoordinateChart_source_subset_interior hpoint.1⟩
  · rintro ⟨hdomain, hinterior⟩
    refine ⟨?_, hdomain⟩
    change point ∈ (interiorEuclideanChart patch.center.val).source ∧
      (extChartAt (𝓡∂ 3) patch.center.val) point ∈ patch.change.target
    refine ⟨?_, hdomain.2.1⟩
    rw [interiorEuclideanChart_source]
    refine ⟨hdomain.1, ?_⟩
    exact ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 3) patch.center.val)
      (by simpa only [extChartAt_source] using hdomain.1)).mp hinterior

theorem mem_interiorCoordinateChart_target (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : radius ≤ patch.radius) {point : SpatialPoint}
    (hpoint : point ∈ closedBall patch.base radius ∩ upperHalfSpace (0 : SpatialIndex)) :
    point ∈ patch.interiorCoordinateChart.chart.target := by
  have hsource : point ∈ patch.change.source := patch.closedBall_subset_source
    (closedBall_subset_closedBall (hradius.trans patch.radius_le_outerRadius) hpoint.1)
  change point ∈ patch.change.source ∧
    patch.change point ∈ (interiorSmoothCoordinateChart patch.center.val).chart.target
  refine ⟨hsource, ?_⟩
  apply BoundaryPoint.mem_interior_target patch.center
  · apply patch.maps_halfSpace
    refine ⟨hsource, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < point 0 from hpoint.2).le
  · rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < patch.change point 0
    rw [patch.change_normal]
    exact hpoint.2

theorem interiorCoordinateChart_target_inter_openCoordinateRegion
    (patch : ConormalBoundaryPatch M) :
    patch.interiorCoordinateChart.chart.target ∩ patch.openCoordinateRegion =
      patch.openCoordinateRegion ∩ upperHalfSpace (0 : SpatialIndex) := by
  ext point
  constructor
  · rintro ⟨htarget, hregion⟩
    refine ⟨hregion, ?_⟩
    have htargetOriginal : patch.change point ∈ interior
        (extChartAt (𝓡∂ 3) patch.center.val).target := by
      have h := htarget.2
      change patch.change point ∈ (interiorEuclideanChart patch.center.val).target at h
      rwa [interiorEuclideanChart_target] at h
    have hrange := interior_mono (extChartAt_target_subset_range patch.center.val) htargetOriginal
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hrange
    change 0 < patch.change point 0 at hrange
    rw [patch.change_normal] at hrange
    exact hrange
  · rintro ⟨hregion, hpositive⟩
    exact ⟨patch.mem_interiorCoordinateChart_target le_rfl
      ⟨ball_subset_closedBall hregion.1, hpositive⟩, hregion⟩

theorem interiorCoordinateChart_metric (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ patch.interiorCoordinateChart.chart.target) :
    patch.interiorCoordinateChart.metricInCoordinates data point = patch.regularityMetric data point := by
  have hsource : point ∈ patch.change.source := hpoint.1
  have hcoefficient : DifferentiableAt ℝ patch.coefficient point :=
    ((patch.coefficient_smooth point hsource).contDiffAt
      (patch.change.open_source.mem_nhds hsource)).differentiableAt (by simp)
  exact BoundaryPoint.shearedInterior_metric patch.center data patch.coefficient patch.change
    patch.formula patch.forward_smooth patch.inverse_smooth hpoint hcoefficient

theorem interiorCoordinateChart_density (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ patch.interiorCoordinateChart.chart.target) :
    patch.interiorCoordinateChart.volumeDensity data point =
      Real.sqrt (patch.regularityMetric data point).det := by
  unfold SmoothCoordinateChart.volumeDensity
  rw [patch.interiorCoordinateChart_metric data hpoint]

theorem parametrization_mem_interior_of_upper (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : radius ≤ patch.radius) {point : SpatialPoint}
    (hpoint : point ∈ closedBall patch.base radius ∩ upperHalfSpace (0 : SpatialIndex)) :
    patch.coordinates.parametrization point ∈ (𝓡∂ 3).interior M := by
  rw [← patch.interiorCoordinateChart_inverse]
  exact patch.interiorCoordinateChart_source_subset_interior
    (patch.interiorCoordinateChart.chart.map_target
      (patch.mem_interiorCoordinateChart_target hradius hpoint))

theorem parametrization_mem_boundary_of_normal_zero (patch : ConormalBoundaryPatch M)
    {radius : ℝ} (hradius : radius ≤ patch.radius) {point : SpatialPoint}
    (hpoint : point ∈ closedBall patch.base radius) (hzero : point (0 : SpatialIndex) = 0) :
    patch.coordinates.parametrization point ∈ (𝓡∂ 3).boundary M := by
  have hsource : point ∈ patch.change.source := patch.closedBall_subset_source
    (closedBall_subset_closedBall (hradius.trans patch.radius_le_outerRadius) hpoint)
  have htarget : patch.change point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target := by
    apply patch.maps_halfSpace
    refine ⟨hsource, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_eq hzero.symm
  have hnormal : patch.change point (0 : SpatialIndex) = 0 := by
    rw [patch.change_normal]
    exact hzero
  have hboundary := BoundaryPoint.inverse_coordinate_mem_boundary patch.center htarget hnormal
  have hparam : patch.coordinates.parametrization point =
      (extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point) := rfl
  rw [hparam]
  exact hboundary

end

end JSPPenrose.ConormalBoundaryPatch
