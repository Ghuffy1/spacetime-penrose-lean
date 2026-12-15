import JSPPenrose.GapComparisonBall

/-! Parameters for a point of contact, including positive scale near the outer rim. -/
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


variable {z p : SpatialPoint} {D K h : ℝ}

theorem contact_step (hR : 0 < R) (hx : x ∈ ball a₀ R)
    (hδ : 0 < δ) (hu : δ*R^4 ≤ R) (hy : dist y x = δ*weight a₀ R x) :
    x ∈ closedBall a₀ (2*R) ∧ y ∈ closedBall a₀ (2*R) ∧
    ∃ h ∈ Ioc (0:ℝ) (R^2), h = R^2 - ‖x-a₀‖^2 ∧
       dist y x ≤ (δ*h)*R^2 ∧ ∃ n : SpatialPoint, ‖n‖ = 1 ∧ y = x + (δ*h^2) • n := by
  have hx' := ball_subset_closedBall hx
  have hy' := weight_room (Subset.rfl : closedBall a₀ R ⊆ _) hu hδ.le x hx'
    (mem_closedBall.mpr hy.le)
  refine ⟨closedBall_subset_closedBall (by linarith : R ≤ 2*R) hx',hy',?_⟩
  let h := R^2 - ‖x-a₀‖^2
  rw [mem_ball,dist_eq_norm] at hx
  have hh : 0 < h := sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (x-a₀)]) hx)
  have hh' : h ≤ R^2 := sub_le_self _ (sq_nonneg _)
  change dist y x = δ*h^2 at hy
  refine ⟨h,⟨hh,hh'⟩,rfl,hy.trans_le ?_,(δ*h^2)⁻¹ • (y-x),?_,?_⟩
  · rw [sq h,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hh' (by positivity)
  · rw [norm_smul,← dist_eq_norm,hy,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity)]
  rw [smul_inv_smul₀ (by positivity),add_sub_cancel]

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
