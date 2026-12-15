import JSPPenrose.ExactRescaling

/-! Scaling of the full metric trace, its gradient and the squared norm of the second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {G K : Field} {R : ℝ}

theorem zoom_trace_value (G K : Field) (R : ℝ) (x : E) :
    tensorTrace (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) x =
      R * tensorTrace (toTensor G) (toTensor K) (R • x) := by
  simp only [tensorTrace,zoom_value,one_smul,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem zoom_trace_partial (G K : Field) (hr : 0 < R) (i : I) (x : E) :
    ∂ₑ i (tensorTrace (toTensor (zoom R 1 G)) (toTensor (zoom R R K))) x =
      R^2 * ∂ₑ i (tensorTrace (toTensor G) (toTensor K)) (R • x) := by
  rw [show tensorTrace (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) =
    fun z => R * tensorTrace (toTensor G) (toTensor K) (R • z) from
      funext (zoom_trace_value G K R)]
  exact derivative_zoom _ hr _ _

theorem zoom_norm_sq (G K : Field) (R : ℝ) (x : E) :
    tensorNormSq (toTensor (zoom R 1 G)) (toTensor (zoom R R K)) x =
      R^2 * tensorNormSq (toTensor G) (toTensor K) (R • x) := by
  simp only [tensorNormSq,zoom_value,one_smul,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end JSPPenrose.RestCorrection
