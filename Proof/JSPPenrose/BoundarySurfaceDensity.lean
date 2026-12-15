module

public import JSPPenrose.BoundaryScalarFlux
public import JSPPenrose.HausdorffVolume
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
The normal flux factor in a boundary chart equals the square root of
the tangential metric determinant. The same quantity is the exact
two-dimensional Hausdorff scaling factor of its tangent-plane map.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold Matrix MeasureTheory Set
open scoped Topology ContDiff Manifold

def tangentialMetric (metric : CovariantTensor) : Matrix (Fin 2) (Fin 2) ℝ :=
  metric.submatrix Fin.succ Fin.succ

theorem tangentialMetric_posDef {metric : CovariantTensor} (hmetric : metric.PosDef) :
    (tangentialMetric metric).PosDef :=
  hmetric.submatrix (Fin.succ_injective 2)

theorem det_mul_inverse_normal_eq_tangentialDet (metric : CovariantTensor)
    (hdet : metric.det ≠ 0) :
    metric.det * metric⁻¹ 0 0 = (tangentialMetric metric).det := by
  have hadjugate : metric.adjugate 0 0 = (tangentialMetric metric).det := by
    simpa [tangentialMetric] using Matrix.adjugate_fin_succ_eq_det_submatrix metric 0 0
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  exact hadjugate

theorem sqrt_det_mul_sqrt_inverse_normal (metric : CovariantTensor)
    (hmetric : metric.PosDef) :
    Real.sqrt metric.det * Real.sqrt (metric⁻¹ 0 0) =
      Real.sqrt (tangentialMetric metric).det := by
  rw [← Real.sqrt_mul hmetric.det_pos.le,
    det_mul_inverse_normal_eq_tangentialDet metric hmetric.det_pos.ne']

namespace BoundaryModel

theorem inclusion_basis (index : Fin 2) :
    inclusion (EuclideanSpace.basisFun (Fin 2) ℝ index) = spatialDirection index.succ := by
  ext row
  refine Fin.cases ?_ (fun row => ?_) row
  · simp [inclusion_zero, spatialDirection, PiLp.single_apply]
  · simp [inclusion_succ, EuclideanSpace.basisFun_apply, spatialDirection, PiLp.single_apply]

end BoundaryModel

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def tangentialInverseDifferential (center : BoundaryPoint M) (point : SpatialPoint) :
    SurfacePoint →L[ℝ] SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point) :=
  (inverseDifferentialWithin center point).comp BoundaryModel.inclusion

theorem tangentialInverseDifferential_normDet (center : BoundaryPoint M)
    (data : SmoothInitialData M) (point : SpatialPoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    (tangentialInverseDifferential center point).toLinearMap.normDet =
      Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data point)).det := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let derivative := (tangentialInverseDifferential center point).toLinearMap
  have hgram : Matrix.gram ℝ (fun index =>
      derivative (EuclideanSpace.basisFun (Fin 2) ℝ index)) =
      tangentialMetric (metricInBoundaryCoordinates center data point) := by
    ext first second
    change inner ℝ
      (inverseDifferentialWithin center point
        (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ first)))
      (inverseDifferentialWithin center point
        (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ second))) = _
    rw [BoundaryModel.inclusion_basis, BoundaryModel.inclusion_basis]
    rfl
  have hsquare := derivative.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [hgram] at hsquare
  change derivative.normDet = _
  rw [← hsquare]
  exact (Real.sqrt_sq derivative.normDet_nonneg).symm

theorem scalarFluxNormalFactor_eq_tangentialDensity (center : BoundaryPoint M)
    (data : SmoothInitialData M) (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    scalarFluxNormalFactor center data point =
      Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
        ((extChartAt (𝓡∂ 3) center.val) point.val))).det := by
  rw [scalarFluxNormalFactor_eq center data point hpoint]
  have hsource : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hpoint
  exact sqrt_det_mul_sqrt_inverse_normal _
    (metricInBoundaryCoordinates_posDef center data
      ((extChartAt (𝓡∂ 3) center.val).map_source hsource))

theorem tangentialInverseDifferential_area (center : BoundaryPoint M)
    (data : SmoothInitialData M) (point : SpatialPoint) (domain : Set SurfacePoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    letI : MeasurableSpace (SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point)) := borel _
    letI : BorelSpace (SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point)) := ⟨rfl⟩
    GeometricMeasure.ofDimension 2
        (SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point))
        (tangentialInverseDifferential center point '' domain) =
      ENNReal.ofReal
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data point)).det) *
        (volume : Measure SurfacePoint) domain := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : MeasurableSpace (SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point)) := borel _
  let : BorelSpace (SpatialTangent ((extChartAt (𝓡∂ 3) center.val).symm point)) := ⟨rfl⟩
  have harea := (tangentialInverseDifferential center point).toLinearMap
    |>.euclideanHausdorffMeasure_image_eq_normDet_mul_volume domain
  rw [tangentialInverseDifferential_normDet center data point] at harea
  simpa only [SurfacePoint, finrank_euclideanSpace_fin,
    GeometricMeasure.ofDimension, ContinuousLinearMap.coe_coe] using harea

end BoundaryPoint

end

end JSPPenrose
