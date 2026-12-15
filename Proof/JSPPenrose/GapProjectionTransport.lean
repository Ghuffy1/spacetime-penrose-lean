import JSPPenrose.GapChartTransport

/-! Exact transformation law for the tangential projection at zero regularization. -/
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


theorem transform_square (h : B * G * Bᵀ = a • Y) (v : CartesianPoint) :
    covSquare G (Bᵀ *ᵥ v) = a * covSquare Y v := by
  have hm : B *ᵥ (G *ᵥ (Bᵀ *ᵥ v)) = (a • Y) *ᵥ v := by
    rw [mulVec_mulVec _ B G,mulVec_mulVec,h]
  unfold covSquare
  rw [mulVec_transpose B v,← dotProduct_mulVec,← mulVec_transpose B v,hm,smul_mulVec,
    dotProduct_smul,smul_eq_mul]

theorem transform_tangent (h : B * G * Bᵀ = a • Y) (ha : a ≠ 0) (v : CartesianPoint) :
    B * tangentMatrix G (Bᵀ *ᵥ v) 0 * Bᵀ = a • tangentMatrix Y v 0 := by
  unfold tangentMatrix
  have hm : B *ᵥ (G *ᵥ (Bᵀ *ᵥ v)) = a • (Y *ᵥ v) := by
    rw [mulVec_mulVec _ B G,mulVec_mulVec,h,smul_mulVec]
  rw [add_zero,add_zero,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,h,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose,hm,smul_vecMulVec,vecMulVec_smul,transform_square h,
    mul_inv,smul_sub]
  simp only [smul_smul]
  congr 2
  field_simp

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
