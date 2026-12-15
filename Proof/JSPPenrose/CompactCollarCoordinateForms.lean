module

public import JSPPenrose.CompactCollarCoordinateDifferential

/-!
The actual compact collar metric and tensor in the interior charts
coincide with the native time-first block fields.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance compactFormsProductChartedSpace :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactFormsProductIsManifold :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

theorem interiorChart_target (center : S) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    (interiorChart (left := left) (right := right) center).chart.target =
      {coordinate | BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target ∧
        left < coordinate 0 ∧ coordinate 0 < right} := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  change ((compactHalfSpaceDiffeomorph (S := S) (left := left) (right := right)).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (nativeInteriorChart (left := left) (right := right) center)).target = _
  simpa only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
    preimage_univ, inter_univ] using nativeInteriorChart_target (left := left) (right := right) center

theorem inclusion_inverseChart_value (center : S) {coordinate : SpatialPoint}
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    rechartedInclusion (left := left) (right := right) ((interiorChart (left := left) (right := right) center).chart.symm coordinate) = coordinatePoint center coordinate := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  change ((chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate),
      ((Set.projIcc left right hinterval.out.le (coordinate 0)) : ℝ)) =
    ((chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate), coordinate 0)
  rw [Set.projIcc_of_mem hinterval.out.le ⟨hleft.le, hright.le⟩]

theorem compact_metricInCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0) [CompactSpace S]
    (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    (interiorChart (left := left) (right := right) center).metricInCoordinates
      (compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) coordinate =
      CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor) coordinate := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  let chart := interiorChart (left := left) (right := right) center
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target (left := left) (right := right)]
    exact ⟨hcoordinate, hleft, hright⟩
  let point := chart.chart.symm coordinate
  have hsource : point.1 ∈ (chartAt SurfacePoint center).source ∧
      left < point.2.val ∧ point.2.val < right := by
    have h := chart.chart.map_target htarget
    rwa [interiorChart_source (left := left) (right := right)] at h
  have hvector (index : SpatialIndex) :
      mfderiv (𝓡∂ 3) model (rechartedInclusion (S := S) (left := left) (right := right)) point
        (chart.inverseDifferential coordinate (spatialDirection index)) =
        coordinateFrame center (rechartedInclusion (left := left) (right := right) point) index := by
    rw [← chart.coordinateVector_in_chart index htarget]
    exact inclusion_coordinateVector (left := left) (right := right) center point hsource.1 hsource.2.1 hsource.2.2 index
  have hvalue : rechartedInclusion (left := left) (right := right) point =
      coordinatePoint center coordinate :=
    inclusion_inverseChart_value (S := S) (left := left) (right := right) center hleft hright
  calc
    _ = metricCoordinates surface data center lapse factor coordinate := by
      ext first second
      change metricForm surface data lapse factor (rechartedInclusion (left := left) (right := right) point)
          (mfderiv (𝓡∂ 3) model (rechartedInclusion (S := S) (left := left) (right := right)) point
            (chart.inverseDifferential coordinate (spatialDirection first)))
          (mfderiv (𝓡∂ 3) model (rechartedInclusion (S := S) (left := left) (right := right)) point
            (chart.inverseDifferential coordinate (spatialDirection second))) = _
      have hframes :=
        congrArg₂ (fun firstVector secondVector : TangentSpace model (rechartedInclusion (left := left) (right := right) point) =>
          metricForm surface data lapse factor (rechartedInclusion (left := left) (right := right) point) firstVector secondVector)
          (hvector first) (hvector second)
      have hpointEvaluation := congrArg (fun location : S × ℝ =>
        metricForm surface data lapse factor location
          (coordinateFrame center location first) (coordinateFrame center location second)) hvalue
      simpa only [metricCoordinates] using hframes.trans hpointEvaluation
    _ = _ := metricCoordinates_eq_blockMetric surface data center lapse factor hcoordinate

theorem compact_tensorInCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0) [CompactSpace S]
    (center : S) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    (interiorChart (left := left) (right := right) center).tensorInCoordinates
      (compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) coordinate =
      CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (scalarCoordinates center normalCorrection) (mixedCoordinates surface data center field)
        (leafMetricCoordinates surface data center factor) coordinate := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  let chart := interiorChart (left := left) (right := right) center
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target (left := left) (right := right)]
    exact ⟨hcoordinate, hleft, hright⟩
  let point := chart.chart.symm coordinate
  have hsource : point.1 ∈ (chartAt SurfacePoint center).source ∧
      left < point.2.val ∧ point.2.val < right := by
    have h := chart.chart.map_target htarget
    rwa [interiorChart_source (left := left) (right := right)] at h
  have hvector (index : SpatialIndex) :
      mfderiv (𝓡∂ 3) model (rechartedInclusion (S := S) (left := left) (right := right)) point
        (chart.inverseDifferential coordinate (spatialDirection index)) =
        coordinateFrame center (rechartedInclusion (left := left) (right := right) point) index := by
    rw [← chart.coordinateVector_in_chart index htarget]
    exact inclusion_coordinateVector (left := left) (right := right) center point hsource.1 hsource.2.1 hsource.2.2 index
  have hvalue : rechartedInclusion (left := left) (right := right) point =
      coordinatePoint center coordinate :=
    inclusion_inverseChart_value (S := S) (left := left) (right := right) center hleft hright
  calc
    _ = tensorCoordinates surface data center lapse factor coefficient normalCorrection field coordinate := by
      ext first second
      change tensorForm surface data lapse factor coefficient normalCorrection field (rechartedInclusion (left := left) (right := right) point)
          (mfderiv (𝓡∂ 3) model (rechartedInclusion (S := S) (left := left) (right := right)) point
            (chart.inverseDifferential coordinate (spatialDirection first)))
          (mfderiv (𝓡∂ 3) model (rechartedInclusion (S := S) (left := left) (right := right)) point
            (chart.inverseDifferential coordinate (spatialDirection second))) = _
      have hframes :=
        congrArg₂ (fun firstVector secondVector : TangentSpace model (rechartedInclusion (left := left) (right := right) point) =>
          tensorForm surface data lapse factor coefficient normalCorrection field
            (rechartedInclusion (left := left) (right := right) point) firstVector secondVector) (hvector first) (hvector second)
      have hpointEvaluation := congrArg (fun location : S × ℝ =>
        tensorForm surface data lapse factor coefficient normalCorrection field location
          (coordinateFrame center location first) (coordinateFrame center location second)) hvalue
      simpa only [tensorCoordinates] using hframes.trans hpointEvaluation
    _ = _ := tensorCoordinates_eq_collarTensor surface data center lapse factor coefficient
      normalCorrection field hcoordinate

end

end JSPPenrose.ProductCollar
