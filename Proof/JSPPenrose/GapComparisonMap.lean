import JSPPenrose.GapSpatialAction

/-! Quadratic contact map with specified first derivative and pure normal second derivative. -/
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

def comparisonMap (x y n : SpatialPoint) (B : CovariantTensor) (c : ℝ) (z : SpatialPoint) :
    SpatialPoint := y + act B (z-x) - (c*‖z-x‖^2) • n

@[simp] theorem comparisonMap_center (x y n : SpatialPoint) (B : CovariantTensor) (c : ℝ) :
    comparisonMap x y n B c x = y := by simp [comparisonMap]

theorem comparisonMap_smooth (x y n : SpatialPoint) (B : CovariantTensor) (c : ℝ) :
    ContDiff ℝ ∞ (comparisonMap x y n B c) := by
  have hs : ContDiff ℝ ∞ (fun z : SpatialPoint => ‖z-x‖^2) :=
    (contDiff_id.sub (contDiff_const (c := x))).norm_sq ℝ
  unfold comparisonMap
  exact (contDiff_const.add ((act B).contDiff.comp (contDiff_id.sub contDiff_const))).sub
    ((contDiff_const.mul hs).smul contDiff_const)

theorem comparisonMap_ball (hy : y = x + (δ*h^2) • n) (z : SpatialPoint) :
    comparisonMap x y n (stepMatrix Q (δ*h)) (δ*D) z - z =
    δ • (h^2 • n + (h • act Q (z-x) - (D*‖z-x‖^2) • n)) := by
  rw [comparisonMap,hy,act_step]
  module

theorem weight_at (he : h = R^2 - ‖x-a₀‖^2) (z : SpatialPoint) :
    weight a₀ R z = (h-2*⟪x-a₀,z-x⟫-‖z-x‖^2)^2 := by
  unfold weight
  rw [he, show z-a₀ = x-a₀+(z-x) by abel, norm_add_sq_real]
  ring

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
