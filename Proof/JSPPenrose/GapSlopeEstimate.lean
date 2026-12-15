import JSPPenrose.GapSpatialAction
import JSPPenrose.GapBallAlgebra

/-! The normal derivative cancels the linear part of the change in radius. -/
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

theorem slope_sq (hD : 0 < D) (hh : 0 < h)
    (hn : ‖n‖ = 1) (hp : ‖p‖ ≤ K*‖z‖) (hz : D*‖z‖ ≤ h) :
    ‖h • p - (D*‖z‖^2) • n‖^2 ≤ ((K+1)*h)^2*‖z‖^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,hn,mul_one,Real.norm_of_nonneg hh.le,
    Real.norm_of_nonneg (show 0 ≤ D*‖z‖^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hp hh.le, mul_le_mul_of_nonneg_right hz (norm_nonneg z)]

theorem local_ball_bound (hD : (K+1)^2+2*R^2+1 ≤ D)
    (hh : 0 < h) (hu : h ≤ R^2) (hn : ‖n‖ = 1) (hQ : ‖act Q z‖ ≤ K*‖z‖)
    (hr : Qᵀ *ᵥ n.ofLp = rowData a₀ x) (hz : D*‖z‖ ≤ h) :
    ‖h^2 • n + (h • act Q z - (D*‖z‖^2) • n)‖ ≤ (h-2*⟪x-a₀,z⟫-‖z‖^2)^2 := by
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (sq_nonneg _),hn,mul_one,
    real_inner_smul_left,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn,one_pow,mul_one,act_row hr]
  exact ball_sq_bound hu (sq_nonneg _) hD (slope_sq hD' hh hn hQ hz)

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
