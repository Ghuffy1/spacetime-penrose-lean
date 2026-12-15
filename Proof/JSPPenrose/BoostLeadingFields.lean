import JSPPenrose.FreeFlux
import JSPPenrose.BoostedFlux

/-! Leading metric and extrinsic curvature of a boosted end. -/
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


variable (b : Boost)

def Boost.shape (b : Boost) (i j : I) : ℝ :=
  (1:CovariantTensor) i j + 2*b.p i*b.p j

def Boost.leadingMetric (b : Boost) : Field := fun i j x =>
  (2*b.m*b.shape i j) * b.potential x

def Boost.leadingTensor (b : Boost) : Field := fun i j x =>
  b.m * b.γ * b.potential x ^ 3 * (2 * (b.p i*b.axis j x + b.p j*b.axis i x) -
    b.shape i j * b.time x)

theorem Boost.time_smooth : ContDiff ℝ ∞ b.time := (innerSL ℝ b.p).contDiff

theorem Boost.axis_smooth (i : I) : ContDiff ℝ ∞ (b.axis i) :=
  (smooth_component i).add (contDiff_const.mul b.time_smooth)

theorem Boost.leading_metric_regular : Regular b.leadingMetric :=
  fun _ _ => contDiff_const.mul b.regular

theorem Boost.leading_tensor_regular : Regular b.leadingTensor := fun i j =>
  (contDiff_const.mul (b.regular.pow 3)).mul
    ((contDiff_const.mul ((contDiff_const.mul (b.axis_smooth j)).add
      (contDiff_const.mul (b.axis_smooth i)))).sub (contDiff_const.mul b.time_smooth))

theorem Boost.shape_trace : (∑ j, b.shape j j) = 3 + 2 * ‖b.p‖^2 := by
  simp only [shape,Matrix.one_apply_eq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
    ← norm_components]
  simp [SpatialIndex]

theorem Boost.shape_apply (x : E) (i : I) :
    (∑ j, b.shape i j * b.axis j x) =
      b.axis i x + 2*b.p i * (b.γ^2 * b.time x) := by
  unfold shape
  simp only [add_mul,Finset.sum_add_distrib]
  rw [row_apply i (fun j => b.axis j x)]
  simp_rw [mul_assoc,← Finset.mul_sum,b.axis_contract]

theorem Boost.leading_tensor_trace (x : E) :
    traceFlat b.leadingTensor x =
      b.m * b.γ * b.potential x ^ 3 * ((1 + 2*‖b.p‖^2)*b.time x) := by
  simp only [traceFlat,leadingTensor,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,b.shape_trace,b.axis_contract]
  rw [b.shell]
  ring

theorem Boost.drift_value {x : E} (hx : 3 < ‖x‖) :
    drift b.p b.potential x = -(b.potential x ^ 3) * (b.γ^2 * b.time x) := by
  unfold drift
  rw [← b.axis_contract,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.potential_partial _ hx]
  ring

end JSPPenrose.RestCorrection
