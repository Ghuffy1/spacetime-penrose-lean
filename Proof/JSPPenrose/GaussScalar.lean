import JSPPenrose.GaussProjection

/-! The twice contracted Gauss equation including the sign of the tensor norm. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {F : SliceFrame} {x : E}

def SliceFrame.total (F : SliceFrame) (x : E) :=
  ∑ k, ∑ j, (F.metric x)⁻¹ k j * F.contracted x k j

theorem gauss_square (g k : TensorField) (x : E) :
    (∑ a, ∑ c, (g x)⁻¹ a c *
      (∑ b, ∑ d, (g x)⁻¹ b d * k x a b * k x c d)) = tensorNormSq g k x := by
  unfold tensorNormSq
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

theorem gauss_trace (g k : TensorField) (x : E) :
    (∑ a, ∑ b, (g x)⁻¹ a b * (tensorTrace g k x * k x a b)) = tensorTrace g k x ^ 2 := by
  have he (t : ℝ) : (∑ a, ∑ b, (g x)⁻¹ a b * (t * k x a b)) = t * tensorTrace g k x := by
    rw [tensorTrace]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,sq]

theorem RegularSlice.gauss_scalar (h : RegularSlice F x) :
    F.total x = 2 * energyDensity F.metric F.form x := by
  unfold SliceFrame.total
  simp only [h.gauss,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [gauss_trace,gauss_square,energyDensity,coordinateScalarCurvature]
  ring

end JSPPenrose.RestCorrection
