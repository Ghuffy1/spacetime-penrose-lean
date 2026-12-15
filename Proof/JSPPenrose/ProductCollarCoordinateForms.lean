module

public import JSPPenrose.ProductCollarFrame
public import JSPPenrose.CollarConformalLeaf
public import JSPPenrose.BoundaryModel

/-!
The genuine collar forms in the time-first coordinate frame. This
identifies their matrices with the previously derived block ansatz.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def coordinateFrame (center : S) (point : S × ℝ) (index : SpatialIndex) : Tangent point :=
  Fin.cases (timeField point)
    (fun index => leafLift (EmbeddedSurface.surfaceCoordinateVector center index) point) index

def coordinatePoint (center : S) (coordinate : SpatialPoint) : S × ℝ :=
  ((chartAt SurfacePoint center).symm (BoundaryModel.projection coordinate), coordinate 0)

def scalarCoordinates (center : S) (function : S × ℝ → ℝ) : SpatialPoint → ℝ :=
  function ∘ coordinatePoint center

def leafMetricCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (factor : S × ℝ → ℝ) : CollarCoordinates.LeafMetricField :=
  fun coordinate => Real.exp (2 * scalarCoordinates center factor coordinate) •
    surface.surfaceChartMetric data center (BoundaryModel.projection coordinate)

def mixedCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : (point : S × ℝ) → SurfaceTangent point.1) :
    CollarCoordinates.LeafCovectorField :=
  fun coordinate index => surface.inducedMetric data (coordinatePoint center coordinate).1
    (field (coordinatePoint center coordinate))
    (EmbeddedSurface.surfaceCoordinateVector center index (coordinatePoint center coordinate).1)

def metricCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse factor : S × ℝ → ℝ) : TensorField :=
  fun coordinate first second => metricForm surface data lapse factor (coordinatePoint center coordinate)
    (coordinateFrame center (coordinatePoint center coordinate) first)
    (coordinateFrame center (coordinatePoint center coordinate) second)

def tensorCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) : TensorField :=
  fun coordinate first second =>
    tensorForm surface data lapse factor coefficient normalCorrection field (coordinatePoint center coordinate)
      (coordinateFrame center (coordinatePoint center coordinate) first)
      (coordinateFrame center (coordinatePoint center coordinate) second)

theorem coordinateFrame_chart_differential (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) (index : SpatialIndex) :
    mfderiv model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center) point
      (coordinateFrame center point index) = BoundaryModel.split.symm (spatialDirection index) := by
  refine Fin.cases ?_ (fun index => ?_) index
  · rw [coordinateChart_differential center hpoint]
    change ((mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1) 0, (1 : ℝ)) =
      BoundaryModel.split.symm (spatialDirection 0)
    rw [map_zero]
    apply Prod.ext
    · change (0 : SurfacePoint) = (BoundaryModel.split.symm (spatialDirection 0)).1
      ext i
      simp [BoundaryModel.split, BoundaryModel.splitLinearEquiv, spatialDirection, Fin.tail, Pi.single_apply]
    · rfl
  · rw [coordinateChart_differential center hpoint]
    change ((mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1)
      ((mfderiv (𝓡 2) 𝓘(ℝ, SurfacePoint) (chartAt SurfacePoint center) point.1).inverse
        (SurfaceCalculus.direction index)), (0 : ℝ)) =
      BoundaryModel.split.symm (spatialDirection index.succ)
    rw [(EmbeddedSurface.surfaceChartDifferential_isInvertible center hpoint).self_apply_inverse]
    apply Prod.ext
    · change SurfaceCalculus.direction index =
        (BoundaryModel.split.symm (spatialDirection index.succ)).1
      ext i
      simp [BoundaryModel.split, BoundaryModel.splitLinearEquiv, spatialDirection, SurfaceCalculus.direction,
        Fin.tail, Pi.single_apply]
    · rfl

theorem coordinateFrame_inverse_differential (center : S) {point : S × ℝ}
    (hpoint : point.1 ∈ (chartAt SurfacePoint center).source) (index : SpatialIndex) :
    (mfderiv model 𝓘(ℝ, SurfacePoint × ℝ) (coordinateChart center) point).inverse
      (BoundaryModel.split.symm (spatialDirection index)) = coordinateFrame center point index := by
  apply (coordinateChart_differential_isInvertible center hpoint).inverse_apply_eq.mpr
  exact (coordinateFrame_chart_differential center hpoint index).symm

theorem metricCoordinates_eq_blockMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse factor : S × ℝ → ℝ) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    metricCoordinates surface data center lapse factor coordinate =
      CollarCoordinates.blockMetric (scalarCoordinates center lapse)
        (leafMetricCoordinates surface data center factor) coordinate := by
  ext first second
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun second => ?_) second
    · simp [metricCoordinates, coordinateFrame, metricForm_apply, timeField,
        CollarCoordinates.blockMetric, scalarCoordinates]
    · simp [metricCoordinates, coordinateFrame, metricForm_apply, timeField, leafLift,
        CollarCoordinates.blockMetric]
  · refine Fin.cases ?_ (fun second => ?_) second
    · simp [metricCoordinates, coordinateFrame, metricForm_apply, timeField, leafLift,
        CollarCoordinates.blockMetric]
    · simp only [metricCoordinates, coordinateFrame, Fin.cases_succ, leafLift, metricForm_apply,
        mul_zero, zero_add, CollarCoordinates.blockMetric, CollarCoordinates.blockTensor_succ_succ,
        leafMetricCoordinates, Matrix.smul_apply, smul_eq_mul]
      simpa only [scalarCoordinates, Function.comp_apply, coordinatePoint] using
        (congrArg (fun value : ℝ => Real.exp (2 * factor (coordinatePoint center coordinate)) * value)
          (surface.surfaceChartMetric_apply data center hcoordinate first second)).symm

theorem tensorCoordinates_eq_collarTensor (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) {coordinate : SpatialPoint}
    (hcoordinate : BoundaryModel.projection coordinate ∈ (chartAt SurfacePoint center).target) :
    tensorCoordinates surface data center lapse factor coefficient normalCorrection field coordinate =
      CollarCoordinates.collarTensor (scalarCoordinates center lapse) (scalarCoordinates center coefficient)
        (scalarCoordinates center normalCorrection) (mixedCoordinates surface data center field)
        (leafMetricCoordinates surface data center factor) coordinate := by
  ext first second
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun second => ?_) second
    · simp [tensorCoordinates, coordinateFrame, tensorForm_apply, timeField,
        CollarCoordinates.collarTensor, scalarCoordinates]
    · simp [tensorCoordinates, coordinateFrame, tensorForm_apply, timeField, leafLift,
        CollarCoordinates.collarTensor, scalarCoordinates, mixedCoordinates]
  · refine Fin.cases ?_ (fun second => ?_) second
    · simp [tensorCoordinates, coordinateFrame, tensorForm_apply, timeField, leafLift,
        CollarCoordinates.collarTensor, scalarCoordinates, mixedCoordinates]
    · simp only [tensorCoordinates, coordinateFrame, Fin.cases_succ, leafLift, tensorForm_apply,
        mul_zero, zero_mul, add_zero, zero_add, CollarCoordinates.collarTensor,
        CollarCoordinates.blockTensor_succ_succ, leafMetricCoordinates, Matrix.smul_apply, smul_eq_mul]
      simpa only [scalarCoordinates, Function.comp_apply, coordinatePoint, mul_assoc] using
        (congrArg (fun value : ℝ => coefficient (coordinatePoint center coordinate) *
            (Real.exp (2 * factor (coordinatePoint center coordinate)) * value))
          (surface.surfaceChartMetric_apply data center hcoordinate first second)).symm

end

end JSPPenrose.ProductCollar
