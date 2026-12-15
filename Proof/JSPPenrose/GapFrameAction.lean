import JSPPenrose.GapSpatialAction
import JSPPenrose.SupportContraction

/-! Coordinate expansions in the transported frame. -/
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


theorem spatial_pair (v : SpatialPoint) (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    fderiv ℝ f x v = v.ofLp ⬝ᵥ grad f x := by
  exact (congrArg (fun z => fderiv ℝ f x z) (decompose_direction v)).trans
    (realize_pair v.ofLp f x)

theorem direction_action (B : CovariantTensor) (i : SpatialIndex) :
    act B (spatialDirection i) = ∑ k, B k i • spatialDirection k := by
  refine (decompose_direction _).trans ?_
  have he : (act B (spatialDirection i)).ofLp = B.col i := by
    rw [act_apply]
    ext k
    simp [mulVec,dotProduct,spatialDirection,PiLp.single_apply]
  simp only [he]
  rfl

theorem direction_inner (i j : SpatialIndex) :
    ⟪spatialDirection i, spatialDirection j⟫ = (1 : CovariantTensor) i j := by
  simp [spatialDirection,EuclideanSpace.inner_single_left,PiLp.single_apply,Matrix.one_apply]

theorem frame_hess (hf : ContDiffAt ℝ 2 f y) (B : CovariantTensor) (i j : SpatialIndex) :
    secondForm f y (act B (spatialDirection i)) (act B (spatialDirection j)) =
      (Bᵀ * hess f y * B) i j := by
  have he (k l : SpatialIndex) : hess f y k l = secondForm f y (spatialDirection k) (spatialDirection l) :=
    Elliptic.secondPartial_eq_fderiv_fderiv hf k l
  simp only [direction_action,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,he]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold secondForm
  ring

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
