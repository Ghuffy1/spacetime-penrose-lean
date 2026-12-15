import JSPPenrose.GapLowerScale
import JSPPenrose.GapExpansionTransform

/-! Normalize any nonzero test covector without changing the transferred lower bound. -/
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


theorem transfer_scale (g K : TensorField) (s k : ℝ) (x y n : SpatialPoint) (B : CovariantTensor)
    (a d : ℝ) (v : CartesianPoint) (hb : 0 < b) :
    transferValue g K s k x y n B a d (b • v) = transferValue g K s k x y n B a d v := by
  have h : lowerTerm g K s y (b • v) 0 = lowerTerm g K s y v 0 := by
    simpa only [mul_zero] using lower_scale g K s y v 0 hb
  rw [transferValue,transferValue,h,mulVec_smul,dotProduct_smul,smul_eq_mul,
    mul_left_comm (2*d) b,lower_scale _ _ _ _ _ _ hb]

theorem transfer_of_unit (h : v ≠ 0)
    (hc : ∀ w : CartesianPoint, ‖w‖ = 1 → l < transferValue g K s k x y n B a d w) :
    l < transferValue g K s k x y n B a d v := by
  have hn := norm_pos_iff.mpr h
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  exact (hc _ he).trans_eq (transfer_scale _ _ _ _ _ _ _ _ _ _ _ (inv_pos.mpr hn))

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
