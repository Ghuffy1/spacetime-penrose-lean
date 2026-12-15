import JSPPenrose.GapExpansionParts

/-! Joint degree zero of the lower terms in the normal covector and scalar correction. -/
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


theorem tangent_scale (ha : a ≠ 0) (G : CovariantTensor) (v : CartesianPoint) :
    tangentMatrix G (a • v) 0 = tangentMatrix G v 0 := by
  unfold tangentMatrix
  rw [covSquare_scale,add_zero,add_zero,mul_inv,mulVec_smul,smul_vecMulVec,vecMulVec_smul]
  simp only [smul_smul]
  congr 2
  field_simp

theorem rem_scale (g : TensorField) (x : SpatialPoint) (v : CartesianPoint) (a d : ℝ) :
    remainderTerm g x (a • v) (a*d) = a • remainderTerm g x v d := by
  have he : symbolTerm g x (a • v) = a • symbolTerm g x v := by
    ext i j
    simp only [symbolTerm,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [remainderTerm,he,mul_smul,← smul_add,← smul_neg,remainderTerm]

theorem lower_scale (g K : TensorField) (s : ℝ) (x : SpatialPoint) (v : CartesianPoint)
    (d : ℝ) (ha : 0 < a) :
    lowerTerm g K s x (a • v) (a*d) = lowerTerm g K s x v d := by
  unfold lowerTerm tangentialValue
  rw [tangent_scale ha.ne',covSquare_scale,add_zero,add_zero,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha.le,mul_inv,rem_scale,contract_smul' _ _ a]
  field_simp

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
