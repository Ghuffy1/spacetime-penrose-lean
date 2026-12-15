import JSPPenrose.ShearedInteriorChart
import JSPPenrose.BoundaryMetricWhitening
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Constant linear coordinate changes and normalization of the actual center metric. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1200000

open Filter Manifold Metric Set Matrix
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

def coordinateLinearChange (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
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

theorem coordinateLinearChange_forward_smooth
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    ContDiffOn ℝ ∞ (coordinateLinearChange center linear)
      (coordinateLinearChange center linear).source :=
  (linear.toContinuousLinearMap.contDiff.add contDiff_const).contDiffOn

theorem coordinateLinearChange_inverse_smooth
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    ContDiffOn ℝ ∞ (coordinateLinearChange center linear).symm
      (coordinateLinearChange center linear).target :=
  (linear.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

theorem coordinateLinearChange_fderiv
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint) :
    fderiv ℝ (coordinateLinearChange center linear) point = linear.toContinuousLinearMap :=
  (linear.toContinuousLinearMap.hasFDerivAt.add_const center).fderiv

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def linearChange (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) : SmoothCoordinateChart M :=
  chart.changeCoordinates (coordinateLinearChange center linear)
    (coordinateLinearChange_forward_smooth center linear)
    (coordinateLinearChange_inverse_smooth center linear)

theorem linearChange_inverse (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint) :
    (chart.linearChange center linear).chart.symm point = chart.chart.symm (linear point + center) := rfl

theorem linearChange_source (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) :
    (chart.linearChange center linear).chart.source = chart.chart.source := by
  ext point
  change (point ∈ chart.chart.source ∧ chart.chart point ∈ (univ : Set SpatialPoint)) ↔ _
  simp only [mem_univ, and_true]

theorem linearChange_target (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint) :
    point ∈ (chart.linearChange center linear).chart.target ↔ linear point + center ∈ chart.chart.target := by
  change (point ∈ (univ : Set SpatialPoint) ∧ linear point + center ∈ chart.chart.target) ↔ _
  simp only [mem_univ, true_and]

theorem linearChange_inverseDifferential_apply
    (chart : SmoothCoordinateChart M) (center : SpatialPoint)
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint)
    (hpoint : point ∈ (chart.linearChange center linear).chart.target) (vector : SpatialPoint) :
    (chart.linearChange center linear).inverseDifferential point vector =
      chart.inverseDifferential (linear point + center) (linear vector) := by
  change (chart.changeCoordinates _ _ _).inverseDifferential point vector = _
  simpa only [coordinateLinearChange_fderiv, ContinuousLinearMap.comp_apply] using!
    congrArg (fun derivative => derivative vector)
      (chart.changeCoordinates_inverseDifferential _ _ _ hpoint)

theorem linearChange_metric (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint)
    (hpoint : point ∈ (chart.linearChange center linear).chart.target) :
    (chart.linearChange center linear).metricInCoordinates data point =
      (BoundaryShear.derivativeMatrix linear.toContinuousLinearMap)ᵀ *
        chart.metricInCoordinates data (linear point + center) *
          BoundaryShear.derivativeMatrix linear.toContinuousLinearMap := by
  simpa only [coordinateLinearChange_fderiv] using!
    chart.changeCoordinates_metric data (coordinateLinearChange center linear)
      (coordinateLinearChange_forward_smooth center linear)
      (coordinateLinearChange_inverse_smooth center linear) hpoint

theorem linearChange_metric_pairing
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (point : SpatialPoint)
    (hpoint : point ∈ (chart.linearChange center linear).chart.target)
    (first second : SpatialPoint) :
    inner ℝ first (Elliptic.matrixCLM ((chart.linearChange center linear).metricInCoordinates data point) second) =
      inner ℝ (linear first) (Elliptic.matrixCLM (chart.metricInCoordinates data (linear point + center))
        (linear second)) := by
  rw [← (chart.linearChange center linear).metric_pairing_inverseDifferential data point,
    chart.linearChange_inverseDifferential_apply center linear point hpoint first,
    chart.linearChange_inverseDifferential_apply center linear point hpoint second]
  exact chart.metric_pairing_inverseDifferential data (linear point + center) _ _

def normalizeCenter (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (hcenter : center ∈ chart.chart.target) : SmoothCoordinateChart M :=
  chart.linearChange center
    (CoupledWarp.faceMetricWhitening (chart.metricInCoordinates data center)
      (chart.metricInCoordinates_posDef data hcenter)).symm

theorem normalizeCenter_metric (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (hcenter : center ∈ chart.chart.target) :
    (chart.normalizeCenter data center hcenter).metricInCoordinates data 0 = 1 := by
  let matrix := chart.metricInCoordinates data center
  let hpositive : matrix.PosDef := chart.metricInCoordinates_posDef data hcenter
  let root := CoupledWarp.faceMetricWhitening matrix hpositive
  let linear := root.symm
  have htarget : (0 : SpatialPoint) ∈ (chart.linearChange center linear).chart.target := by
    rw [chart.linearChange_target, map_zero, zero_add]
    exact hcenter
  have hoperator : Elliptic.matrixCLM
      ((chart.linearChange center linear).metricInCoordinates data 0) = 1 := by
    apply ContinuousLinearMap.ext
    intro vector
    apply ext_inner_left ℝ
    intro first
    rw [chart.linearChange_metric_pairing data center linear 0 htarget]
    simp only [map_zero, zero_add]
    change inner ℝ (root.symm first) (Elliptic.matrixCLM matrix (root.symm vector)) =
      inner ℝ first vector
    rw [← CoupledWarp.faceMetricWhitening_square matrix hpositive]
    change inner ℝ (root.symm first) (root (root (root.symm vector))) = _
    rw [root.apply_symm_apply]
    have hpair := root.toContinuousLinearMap.adjoint_inner_right (root.symm first) vector
    rw [CoupledWarp.faceMetricWhitening_selfadjoint] at hpair
    change inner ℝ (root.symm first) (root vector) = inner ℝ (root (root.symm first)) vector at hpair
    rw [root.apply_symm_apply] at hpair
    exact hpair
  change (chart.linearChange center linear).metricInCoordinates data 0 = 1
  apply (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).injective
  simpa only [map_one] using! hoperator

end SmoothCoordinateChart

end

end JSPPenrose
