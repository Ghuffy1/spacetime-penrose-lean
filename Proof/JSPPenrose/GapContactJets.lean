import JSPPenrose.GapFrameAction
import JSPPenrose.GapPullBilinear

/-! Pullback identities for the coordinate gradient and Hessian. -/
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


open Elliptic CoupledWarp AsymptoticEnd ContinuousLinearMap
variable {B : CovariantTensor} {d : ℝ} {f : SpatialPoint → ℝ}


theorem pull_grad (x n : SpatialPoint) (B : CovariantTensor) (d : ℝ)
    (hf : ContDiffAt ℝ 2 f y) :
    grad (f ∘ comparisonMap x y n B d) x = Bᵀ *ᵥ grad f y := by
  ext i
  change fderiv ℝ (f ∘ comparisonMap x y n B d) x (spatialDirection i) = _
  rw [(pull_arc x n _ B d hf).1,direction_action,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem pull_hess (x n : SpatialPoint) (B : CovariantTensor) (d : ℝ)
    (hf : ContDiffAt ℝ 2 f y) :
    hess (f ∘ comparisonMap x y n B d) x =
      Bᵀ * hess f y * B - (2*d*(n.ofLp ⬝ᵥ grad f y)) • (1 : CovariantTensor) := by
  ext i j
  have he : hess (f ∘ comparisonMap x y n B d) x i j =
      secondForm (f ∘ comparisonMap x y n B d) x (spatialDirection i) (spatialDirection j) :=
    Elliptic.secondPartial_eq_fderiv_fderiv (comparisonMap_comp x n B d hf) i j
  rw [he,pull_bilinear _ _ _ _ _ _ hf,frame_hess hf,spatial_pair,direction_inner]
  rfl

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
