import JSPPenrose.OutwardCollarCoordinateMetric
import JSPPenrose.FullMetricLocalMomentum
import JSPPenrose.TraceReversedScaling
import JSPPenrose.SurfaceSeamCoefficients

/-!
The normalized constructed-side metric and trace-reversed momentum row
on the initial leaf. The normal correction remains arbitrary and cancels
from that row by the exact trace formula.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem outwardCoordinateTensor_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) (hfactorZero : ∀ point, factor (point, 0) = 0)
    (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    let point := (chartAt SurfacePoint center).symm coordinate
    outwardCoordinateTensor surface data center lapse factor coefficient normalCorrection field
      hlapse hpositive (CollarCoordinates.leafInclusion 0 coordinate) =
        CollarCoordinates.blockTensor
          (coefficient (point, 0) + normalCorrection (point, 0) / lapse (point, 0))
          (fun index => -surface.inducedMetric data point (field (point, 0))
            (EmbeddedSurface.surfaceCoordinateVector center index point))
          (coefficient (point, 0) • surface.surfaceChartMetric data center coordinate) := by
  let point := (chartAt SurfacePoint center).symm coordinate
  have hpoint : coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate) = (point, 0) := by
    simp [coordinatePoint, point, CollarCoordinates.leafInclusion, BoundaryModel.projection_inclusion]
    rfl
  have hform (first second : SurfaceTangent point × ℝ) :=
    outward_native_tensor_zero surface data lapse factor coefficient normalCorrection field
      hlapse hpositive point (hfactorZero point) first second
  ext row column
  change SmoothMetricPullback.tensor
    (tensorForm surface data lapse factor coefficient normalCorrection field)
    (outwardTimeScaling lapse hlapse hpositive)
    (coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate))
    (coordinateFrame center (coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate)) row)
    (coordinateFrame center (coordinatePoint center (CollarCoordinates.leafInclusion 0 coordinate)) column) = _
  rw [hpoint, hform]
  refine Fin.cases ?_ (fun row => ?_) row
  · refine Fin.cases ?_ (fun column => ?_) column
    · simp [coordinateFrame, timeField]
      rfl
    · simp [coordinateFrame, timeField, leafLift]
      rfl
  · refine Fin.cases ?_ (fun column => ?_) column
    · simp [coordinateFrame, timeField, leafLift]
      rfl
    · simp only [coordinateFrame, Fin.cases_succ, leafLift, mul_zero, zero_mul, sub_zero,
        zero_add, CollarCoordinates.blockTensor_succ_succ, Matrix.smul_apply, smul_eq_mul]
      exact congrArg (fun value : ℝ => coefficient (point, 0) * value)
        (surface.surfaceChartMetric_apply data center hcoordinate row column).symm

theorem normalized_block_trace (leaf : CollarCoordinates.LeafMatrix) (coefficient correction : ℝ)
    (mixed : Fin 2 → ℝ) (hdet : leaf.det ≠ 0)
    (hsymmetric : ∀ row column, leaf row column = leaf column row) :
    CollarCoordinates.fullTensorTrace (CollarCoordinates.blockTensor 1 0 leaf)
      (CollarCoordinates.blockTensor (coefficient + correction) (-mixed) (coefficient • leaf)) =
        3 * coefficient + correction := by
  have h := CollarCoordinates.collarTensor_trace (fun _ : SpatialPoint => 1)
    (fun _ => coefficient) (fun _ => correction) (fun _ => -mixed) (fun _ => leaf)
    (0 : SpatialPoint) one_ne_zero hdet hsymmetric
  simpa only [tensorTrace, CollarCoordinates.blockMetric, CollarCoordinates.collarTensor,
    one_pow, one_mul, div_one, CollarCoordinates.fullTensorTrace] using h

theorem normalized_block_momentum_row (leaf : CollarCoordinates.LeafMatrix)
    (coefficient correction scale : ℝ) (mixed : Fin 2 → ℝ)
    (hdet : leaf.det ≠ 0) (hsymmetric : ∀ row column, leaf row column = leaf column row)
    (index : SpatialIndex) :
    (scale • (CollarCoordinates.blockTensor (coefficient + correction) (-mixed) (coefficient • leaf) -
      CollarCoordinates.fullTensorTrace (CollarCoordinates.blockTensor 1 0 leaf)
        (CollarCoordinates.blockTensor (coefficient + correction) (-mixed) (coefficient • leaf)) •
          CollarCoordinates.blockTensor 1 0 leaf)) 0 index =
      Fin.cases (-2 * scale * coefficient) (fun index => -scale * mixed index) index := by
  rw [normalized_block_trace leaf coefficient correction mixed hdet hsymmetric]
  refine Fin.cases ?_ (fun index => ?_) index
  · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      CollarCoordinates.blockTensor_zero_zero, Fin.cases_zero]
    ring
  · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      CollarCoordinates.blockTensor_zero_succ, Fin.cases_succ, Pi.neg_apply, Pi.zero_apply,
      mul_zero, sub_zero]
    ring

theorem outwardCoordinateMomentum_row (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (hfactorZero : ∀ point, factor (point, 0) = 0)
    (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (scale : ℝ) (index : SpatialIndex) :
    let point := (chartAt SurfacePoint center).symm coordinate
    (scale • CollarCoordinates.fullTraceReversedField
      (outwardCoordinateMetric surface data center lapse factor hlapse hpositive)
      (outwardCoordinateTensor surface data center lapse factor coefficient normalCorrection field
        hlapse hpositive) (CollarCoordinates.leafInclusion 0 coordinate)) 0 index =
      Fin.cases (-2 * scale * coefficient (point, 0))
        (fun index => -scale * surface.inducedMetric data point (field (point, 0))
          (EmbeddedSurface.surfaceCoordinateVector center index point)) index := by
  let point := (chartAt SurfacePoint center).symm coordinate
  have hg := outwardCoordinateMetric_zero surface data lapse factor hlapse hfactor hpositive
    hfactorZero center coordinate hcoordinate
  have hk := outwardCoordinateTensor_zero surface data lapse factor coefficient normalCorrection field
    hlapse hpositive hfactorZero center coordinate hcoordinate
  change (scale • (outwardCoordinateTensor surface data center lapse factor coefficient normalCorrection
      field hlapse hpositive (CollarCoordinates.leafInclusion 0 coordinate) -
    CollarCoordinates.fullTensorTrace
      (outwardCoordinateMetric surface data center lapse factor hlapse hpositive
        (CollarCoordinates.leafInclusion 0 coordinate))
      (outwardCoordinateTensor surface data center lapse factor coefficient normalCorrection field
        hlapse hpositive (CollarCoordinates.leafInclusion 0 coordinate)) •
      outwardCoordinateMetric surface data center lapse factor hlapse hpositive
        (CollarCoordinates.leafInclusion 0 coordinate))) 0 index = _
  rw [hg, hk]
  exact normalized_block_momentum_row (surface.surfaceChartMetric data center coordinate)
    (coefficient (point, 0)) (normalCorrection (point, 0) / lapse (point, 0)) scale
    (fun index => surface.inducedMetric data point (field (point, 0))
      (EmbeddedSurface.surfaceCoordinateVector center index point))
    (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos.ne'
    (surface.surfaceChartMetric_symmetric data center coordinate) index

end

end JSPPenrose.ProductCollar
