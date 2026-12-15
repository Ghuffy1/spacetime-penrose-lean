import JSPPenrose.OrientedProductCollarData
import JSPPenrose.CollarLeafRestriction
import JSPPenrose.CompactCollarCoordinateForms

/-!
Coordinate matrices of the constructed collar after reversing and
normalizing its time coordinate. The full derivative carries every
off-seam mixed component.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

def outwardCoordinateMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) : TensorField := fun coordinate row column =>
  let point := coordinatePoint center coordinate
  let scaling := outwardTimeScaling lapse hlapse hpositive
  metricForm surface data lapse factor (scaling point)
    (mfderiv model model scaling point (coordinateFrame center point row))
    (mfderiv model model scaling point (coordinateFrame center point column))

def outwardCoordinateTensor (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) : TensorField := fun coordinate row column =>
  let point := coordinatePoint center coordinate
  let scaling := outwardTimeScaling lapse hlapse hpositive
  tensorForm surface data lapse factor coefficient normalCorrection field (scaling point)
    (mfderiv model model scaling point (coordinateFrame center point row))
    (mfderiv model model scaling point (coordinateFrame center point column))

theorem outwardCompactInclusion_coordinateVector (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) (center : S)
    (point : S × Icc left right) (hpoint : point.1 ∈ (chartAt SurfacePoint center).source)
    (hleft : left < point.2.val) (hright : point.2.val < right) (index : SpatialIndex) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    mfderiv (𝓡∂ 3) model (outwardCompactInclusion lapse hlapse hpositive) point
        ((interiorChart (left:=left) (right:=right) center).coordinateVector index point) =
      mfderiv model model (outwardTimeScaling lapse hlapse hpositive) (rechartedInclusion point)
        (coordinateFrame center (rechartedInclusion point) index) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  change mfderiv (𝓡∂ 3) model
    (outwardTimeScaling lapse hlapse hpositive ∘ rechartedInclusion) point
      ((interiorChart (left:=left) (right:=right) center).coordinateVector index point) = _
  rw [mfderiv_comp point
    ((outwardTimeScaling lapse hlapse hpositive).contMDiffAt.mdifferentiableAt (by simp))
    (rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  change mfderiv model model (outwardTimeScaling lapse hlapse hpositive) (rechartedInclusion point)
    (mfderiv (𝓡∂ 3) model rechartedInclusion point ((interiorChart (left:=left) (right:=right) center).coordinateVector index point)) = _
  rw [inclusion_coordinateVector center point hpoint hleft hright]

theorem outwardCompactInitialData_coordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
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
    (hleaf : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target)
    (hleft : left < coordinate 0) (hright : coordinate 0 < right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    let actual := outwardCompactInitialData (left:=left) (right:=right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    (interiorChart (left:=left) (right:=right) center).metricInCoordinates actual coordinate =
        outwardCoordinateMetric surface data center lapse factor hlapse hpositive coordinate ∧
      (interiorChart (left:=left) (right:=right) center).tensorInCoordinates actual coordinate =
        outwardCoordinateTensor surface data center lapse factor coefficient normalCorrection field
          hlapse hpositive coordinate := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  let chart := interiorChart (left := left) (right := right) center
  let point := chart.chart.symm coordinate
  have htarget : coordinate ∈ chart.chart.target := by
    rw [interiorChart_target]
    exact ⟨hleaf, hleft, hright⟩
  have hsource : point.1 ∈ (chartAt SurfacePoint center).source ∧
      left < point.2.val ∧ point.2.val < right := by
    have h := chart.chart.map_target htarget
    rwa [interiorChart_source] at h
  have hvector (index : SpatialIndex) :
      mfderiv (𝓡∂ 3) model (outwardCompactInclusion lapse hlapse hpositive) point
          (chart.inverseDifferential coordinate (spatialDirection index)) =
        mfderiv model model (outwardTimeScaling lapse hlapse hpositive) (rechartedInclusion point)
          (coordinateFrame center (rechartedInclusion point) index) := by
    rw [← chart.coordinateVector_in_chart index htarget]
    exact outwardCompactInclusion_coordinateVector lapse hlapse hpositive center point
      hsource.1 hsource.2.1 hsource.2.2 index
  have hvalue := inclusion_inverseChart_value (S := S) center hleft hright
  constructor
  · ext row column
    change metricForm surface data lapse factor (outwardCompactInclusion lapse hlapse hpositive point)
      (mfderiv (𝓡∂ 3) model (outwardCompactInclusion lapse hlapse hpositive) point
        (chart.inverseDifferential coordinate (spatialDirection row)))
      (mfderiv (𝓡∂ 3) model (outwardCompactInclusion lapse hlapse hpositive) point
        (chart.inverseDifferential coordinate (spatialDirection column))) = _
    rw [hvector row, hvector column]
    let scaling := outwardTimeScaling lapse hlapse hpositive
    exact congrArg (fun y : S × ℝ => metricForm surface data lapse factor (scaling y)
      (mfderiv model model scaling y (coordinateFrame center y row))
      (mfderiv model model scaling y (coordinateFrame center y column))) hvalue
  · ext row column
    change tensorForm surface data lapse factor coefficient normalCorrection field
      (outwardCompactInclusion lapse hlapse hpositive point)
      (mfderiv (𝓡∂ 3) model (outwardCompactInclusion lapse hlapse hpositive) point
        (chart.inverseDifferential coordinate (spatialDirection row)))
      (mfderiv (𝓡∂ 3) model (outwardCompactInclusion lapse hlapse hpositive) point
        (chart.inverseDifferential coordinate (spatialDirection column))) = _
    rw [hvector row, hvector column]
    let scaling := outwardTimeScaling lapse hlapse hpositive
    exact congrArg (fun y : S × ℝ => tensorForm surface data lapse factor coefficient normalCorrection field (scaling y)
      (mfderiv model model scaling y (coordinateFrame center y row))
      (mfderiv model model scaling y (coordinateFrame center y column))) hvalue

theorem outwardCoordinateMetric_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (hfactorZero : ∀ point, factor (point, 0) = 0)
    (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    outwardCoordinateMetric surface data center lapse factor hlapse hpositive
      (CollarCoordinates.leafInclusion 0 coordinate) =
        CollarCoordinates.blockTensor 1 0 (surface.surfaceChartMetric data center coordinate) := by
  let point := (chartAt SurfacePoint center).symm coordinate
  have hpoint : coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate) = (point, 0) := by
    simp only [coordinatePoint, CollarCoordinates.leafInclusion_zero]
    simp [point, CollarCoordinates.leafInclusion, BoundaryModel.projection_inclusion]
  have hform (first second : SurfaceTangent point × ℝ) :=
    outward_native_metric_zero surface data lapse factor hlapse hfactor hpositive point
      (hfactorZero point) first second
  ext row column
  change SmoothMetricPullback.form (smoothMetric surface data lapse factor hlapse hfactor hpositive)
    (outwardTimeScaling lapse hlapse hpositive)
    (coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate))
    (coordinateFrame center (coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate)) row)
    (coordinateFrame center (coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate)) column) = _
  rw [hpoint, hform]
  refine Fin.cases ?_ (fun row => ?_) row
  · refine Fin.cases ?_ (fun column => ?_) column
    · simp [coordinateFrame, timeField]
    · simp [coordinateFrame, timeField, leafLift]
  · refine Fin.cases ?_ (fun column => ?_) column
    · simp [coordinateFrame, timeField, leafLift]
    · simp only [coordinateFrame, Fin.cases_succ, leafLift, zero_mul, zero_add, CollarCoordinates.blockTensor_succ_succ]
      exact (surface.surfaceChartMetric_apply data center hcoordinate row column).symm

end

end JSPPenrose.ProductCollar
