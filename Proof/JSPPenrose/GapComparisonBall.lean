import JSPPenrose.GapComparisonMap
import JSPPenrose.GapSlopeEstimate

/-! The map remains in the prescribed moving closed ball in a neighborhood of contact. -/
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

theorem comparisonMap_near (hx : x ∈ ball a₀ R) (he : h = R^2 - ‖x-a₀‖^2)
    (hδ : 0 < δ) (hy : y = x + (δ*h^2) • n) (hn : ‖n‖ = 1)
    (hD : (K+1)^2+2*R^2+1 ≤ D) (hQ : ∀ z : SpatialPoint, ‖act Q z‖ ≤ K*‖z‖)
    (hr : Qᵀ *ᵥ n.ofLp = rowData a₀ x) :
    ∀ᶠ z in 𝓝 x, comparisonMap x y n (stepMatrix Q (δ*h)) (δ*D) z ∈
      closedBall z (δ * weight a₀ R z) := by
  rw [mem_ball,dist_eq_norm] at hx
  have hh : 0 < h := by rw [he]; exact sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (x-a₀)]) hx)
  have hu : h ≤ R^2 := he.trans_le (sub_le_self _ (sq_nonneg _))
  have hc : ContinuousAt (fun z : SpatialPoint => D*‖z-x‖) x := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (show D*‖x-x‖ < h by simpa using hh))] with z hz
  rw [mem_closedBall,dist_eq_norm,comparisonMap_ball hy,norm_smul,Real.norm_of_nonneg hδ.le,weight_at he]
  exact mul_le_mul_of_nonneg_left (local_ball_bound hD hh hu hn (hQ _) hr hz.le) hδ.le

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
