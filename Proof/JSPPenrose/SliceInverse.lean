import JSPPenrose.SliceConnection

/-! Differentiating the inverse of the induced metric in the tangent frame. -/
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

def SliceFrame.gamma (F : SliceFrame) (j : I) (x : E) : CovariantTensor :=
  Matrix.of fun a i => coordinateChristoffel F.metric x a j i

theorem SliceBasis.inv_symm (h : SliceBasis F x) (i j : I) :
    (F.metric x)⁻¹ i j = (F.metric x)⁻¹ j i := by
  simpa [Matrix.conjTranspose_apply] using
    congrArg (fun M : CovariantTensor => M j i) h.positive.inv.isHermitian.eq

theorem SliceCompatible.metric_matrix (h : SliceCompatible F x) (j : I) :
    tensorPartialDerivative j F.metric x =
      (F.gamma j x).transpose * F.metric x + F.metric x * F.gamma j x := by
  ext a b
  change ∂ₑ j (fun z => F.metric z a b) x = _
  rw [h.derivative,h.resolve,h.resolve]
  simp only [lor_add,lor_sum,lor_smul,h.toSliceBasis.ortho,mul_zero,zero_add,
    Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,SliceFrame.gamma,Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [mul_comm,lor_comm]
    rfl

theorem SliceCompatible.inverse_matrix (h : SliceCompatible F x) (j : I) :
    tensorPartialDerivative j (fun z => (F.metric z)⁻¹) x =
      -((F.metric x)⁻¹ * (F.gamma j x).transpose + F.gamma j x * (F.metric x)⁻¹) := by
  have hu := isUnit_iff_ne_zero.mpr h.positive.det_pos.ne'
  rw [tensorPartialDerivative_inverse h.metric_smooth h.positive.det_pos.ne',h.metric_matrix,
    mul_add,add_mul,← mul_assoc (F.metric x)⁻¹ (F.metric x),
    Matrix.nonsing_inv_mul _ hu,one_mul,mul_assoc _ (_ * _) (F.metric x)⁻¹,
    mul_assoc (F.gamma j x).transpose,Matrix.mul_nonsing_inv _ hu,mul_one]

theorem SliceCompatible.inverse_part (h : SliceCompatible F x) (i a b : I) :
    ∂ₑ i (fun z => (F.metric z)⁻¹ a b) x =
      -((∑ c, (F.metric x)⁻¹ a c * coordinateChristoffel F.metric x b i c) +
        ∑ c, coordinateChristoffel F.metric x a i c * (F.metric x)⁻¹ c b) := by
  change tensorPartialDerivative i (fun z => (F.metric z)⁻¹) x a b = _
  rw [h.inverse_matrix]
  rfl

end JSPPenrose.RestCorrection
