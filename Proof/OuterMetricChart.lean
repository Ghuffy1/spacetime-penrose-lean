module

public import JSPPenrose.ShearedInteriorChart
public import OuterBoundaryWhitening
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Constant linear coordinate changes and normalization of the actual center metric. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set Matrix
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

def outerLinearCoordinates (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    OpenPartialHomeomorph SpatialPoint SpatialPoint where
  toFun point := linear point + center
  invFun point := linear.symm (point - center)
  source := univ
  target := univ
  map_source' := by simp
  map_target' := by simp
  left_inv' := by
    intro point _
    simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  right_inv' := by
    intro point _
    simp only [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  continuousOn_toFun := (linear.continuous.add continuous_const).continuousOn
  continuousOn_invFun := (linear.symm.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  open_source := isOpen_univ
  open_target := isOpen_univ

theorem outerLinearCoordinates_forward_smooth
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    ContDiffOn ℝ ∞ (outerLinearCoordinates center linear)
      (outerLinearCoordinates center linear).source :=
  (linear.toContinuousLinearMap.contDiff.add contDiff_const).contDiffOn

theorem outerLinearCoordinates_inverse_smooth
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    ContDiffOn ℝ ∞ (outerLinearCoordinates center linear).symm
      (outerLinearCoordinates center linear).target :=
  (linear.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

theorem outerLinearCoordinates_fderiv
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint) :
    fderiv ℝ (outerLinearCoordinates center linear) point = linear.toContinuousLinearMap :=
  (linear.toContinuousLinearMap.hasFDerivAt.add_const center).fderiv

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def outerLinearChange (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) : SmoothCoordinateChart M :=
  chart.changeCoordinates (outerLinearCoordinates center linear)
    (outerLinearCoordinates_forward_smooth center linear)
    (outerLinearCoordinates_inverse_smooth center linear)

theorem outerLinearChange_inverse (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint) :
    (chart.outerLinearChange center linear).chart.symm point = chart.chart.symm (linear point + center) := rfl

theorem outerLinearChange_source (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    (chart.outerLinearChange center linear).chart.source = chart.chart.source := by
  ext point
  change (point ∈ chart.chart.source ∧ chart.chart point ∈ (univ : Set SpatialPoint)) ↔ _
  simp only [mem_univ, and_true]

theorem outerLinearChange_target (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint) :
    point ∈ (chart.outerLinearChange center linear).chart.target ↔ linear point + center ∈ chart.chart.target := by
  change (point ∈ (univ : Set SpatialPoint) ∧ linear point + center ∈ chart.chart.target) ↔ _
  simp only [mem_univ, true_and]

theorem outerLinearChange_metric (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint)
    (hpoint : point ∈ (chart.outerLinearChange center linear).chart.target) :
    (chart.outerLinearChange center linear).metricInCoordinates data point =
      (BoundaryShear.derivativeMatrix linear.toContinuousLinearMap)ᵀ *
        chart.metricInCoordinates data (linear point + center) *
          BoundaryShear.derivativeMatrix linear.toContinuousLinearMap := by
  have hp : outerLinearCoordinates center linear point = linear point + center := rfl
  simpa only [outerLinearChange, outerLinearCoordinates_fderiv, hp] using
    chart.changeCoordinates_metric data (outerLinearCoordinates center linear)
      (outerLinearCoordinates_forward_smooth center linear)
      (outerLinearCoordinates_inverse_smooth center linear) hpoint

def outerNormalizeCenter (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (hcenter : center ∈ chart.chart.target) : SmoothCoordinateChart M :=
  chart.outerLinearChange center
    (OuterAtlas.faceMetricWhitening (chart.metricInCoordinates data center)
      (chart.metricInCoordinates_posDef data hcenter)).symm

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem outerNormalizeCenter_metric (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (hcenter : center ∈ chart.chart.target) :
    (chart.outerNormalizeCenter data center hcenter).metricInCoordinates data 0 = 1 := by
  let matrix := chart.metricInCoordinates data center
  let hpositive : matrix.PosDef := chart.metricInCoordinates_posDef data hcenter
  let root := OuterAtlas.faceMetricWhitening matrix hpositive
  let linear := root.symm
  have htarget : (0 : SpatialPoint) ∈ (chart.outerLinearChange center linear).chart.target := by
    rw [chart.outerLinearChange_target, map_zero, zero_add]
    exact hcenter
  change (chart.outerLinearChange center linear).metricInCoordinates data 0 = 1
  rw [chart.outerLinearChange_metric data center linear 0 htarget,map_zero,zero_add]
  let T := CFC.sqrt matrix
  have ht : T.PosDef := (IsStrictlyPositive.sqrt matrix hpositive.isStrictlyPositive).posDef
  have hU : IsUnit T.det := isUnit_iff_ne_zero.mpr ht.det_pos.ne'
  have hj : BoundaryShear.derivativeMatrix linear.toContinuousLinearMap = T⁻¹ := by
    ext i j
    rw [BoundaryShear.derivativeMatrix_apply]
    change root.symm (spatialDirection j) i = T⁻¹ i j
    rw [OuterAtlas.faceMetricWhitening_inverse_apply]
    simp [T,Elliptic.matrixCLM_apply,spatialDirection]
  have htr : (T⁻¹)ᵀ = T⁻¹ := by
    ext i j
    exact congrFun (congrFun ht.inv.isHermitian.star_eq i) j
  have hsq : T*T=matrix := CFC.sqrt_mul_sqrt_self matrix hpositive.posSemidef.nonneg
  change (BoundaryShear.derivativeMatrix linear.toContinuousLinearMap)ᵀ * matrix * _ = 1
  rw [hj,htr,←hsq,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hU,Matrix.one_mul, Matrix.mul_nonsing_inv _ hU]

end SmoothCoordinateChart

end

end JSPPenrose

#print axioms JSPPenrose.SmoothCoordinateChart.outerNormalizeCenter_metric

