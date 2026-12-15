import JSPPenrose.GapTraceTransport
import JSPPenrose.GapProjectionTransport
import JSPPenrose.GapContactJets

/-! Separation of the principal part from the Christoffel and normal terms in a test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {B : CovariantTensor} {d s l k : ℝ} {K : TensorField} {f : SpatialPoint → ℝ}
open AsymptoticEnd


def symbolTerm (g : TensorField) (x : SpatialPoint) (v : CartesianPoint) : CovariantTensor :=
  fun i j => ∑ k, gamma g x k i j * v k

def remainderTerm (g : TensorField) (x : SpatialPoint) (v : CartesianPoint) (a : ℝ) :
    CovariantTensor := -(a • (1 : CovariantTensor) + symbolTerm g x v)

def lowerTerm (g K : TensorField) (s : ℝ) (x : SpatialPoint) (v : CartesianPoint) (a : ℝ) : ℝ :=
  tangentialValue (g x)⁻¹ (s • K x) v (remainderTerm g x v a) 0 0

def principalTerm (G : CovariantTensor) (v : CartesianPoint) (H : CovariantTensor) : ℝ :=
  (Real.sqrt (covSquare G v))⁻¹ * tensorTrace (tangentMatrix G v 0) H

theorem split_test (g K : TensorField) (s : ℝ) (f : SpatialPoint → ℝ)
    (x : SpatialPoint) (v : CartesianPoint) (a : ℝ) (H : CovariantTensor)
    (hv : grad f x = v) (hh : hess f x = H - a • (1 : CovariantTensor)) :
    levelTest g K s f x = lowerTerm g K s x v a + principalTerm (g x)⁻¹ v H := by
  have he : coordinateHessian g f x = H - (a • (1 : CovariantTensor) + symbolTerm g x v) := by
    change hess f x - symbolTerm g x (grad f x) = _
    rw [hh,hv,sub_sub]
  unfold levelTest lowerTerm principalTerm remainderTerm tangentialValue
  rw [he,hv,add_zero,contract_sub,← zero_sub (a • (1 : CovariantTensor) + symbolTerm g x v),contract_sub]
  simp only [tensorTrace,Matrix.zero_apply,mul_zero,Finset.sum_const_zero]
  ring

theorem principal_transform (h : B * G * Bᵀ = a^2 • Y) (ha : 0 < a)
    (v : CartesianPoint) (H : CovariantTensor) :
    principalTerm G (Bᵀ *ᵥ v) (Bᵀ * H * B) = a * principalTerm Y v H := by
  unfold principalTerm
  rw [trace_transform,transform_tangent h (by positivity),transform_square h,contract_smul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,mul_inv]
  field_simp

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
