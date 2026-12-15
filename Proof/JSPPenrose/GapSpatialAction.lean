import JSPPenrose.GapChartTransport
import JSPPenrose.GapWeight

/-! The conformal step as a Euclidean linear map and the exact normal derivative. -/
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


def act : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
  LinearMap.toContinuousLinearMap
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap)

theorem act_apply (Q : CovariantTensor) (z : SpatialPoint) :
    (act Q z).ofLp = Q *ᵥ z.ofLp := rfl

theorem act_step (Q : CovariantTensor) (t : ℝ) (z : SpatialPoint) :
    act (stepMatrix Q t) z = z + t • act Q z := by
  apply WithLp.ofLp_injective
  rw [act_apply,stepMatrix,add_mulVec,one_mulVec,smul_mulVec]
  rfl

theorem act_bound (hC : 0 ≤ C) :
    ∃ K > (0:ℝ), ∀ Q : CovariantTensor, ‖Q‖ ≤ C → ∀ z : SpatialPoint, ‖act Q z‖ ≤ K*‖z‖ := by
  refine ⟨‖act‖ * C + 1,by positivity,?_⟩
  intro Q hQ z
  exact (act Q).le_of_opNorm_le
    (((act.le_opNorm Q).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))).trans
      (le_add_of_nonneg_right zero_le_one)) z

theorem inner_dot (x y : SpatialPoint) :
    ⟪x,y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem act_row (h : Qᵀ *ᵥ n.ofLp = rowData a₀ x) (z : SpatialPoint) :
    ⟪n,act Q z⟫ = (-4:ℝ)*⟪x-a₀,z⟫ := by
  rw [inner_dot,act_apply,dotProduct_mulVec,← mulVec_transpose,h,rowData,smul_dotProduct,
    smul_eq_mul,inner_dot]

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
