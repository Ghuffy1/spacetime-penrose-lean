import JSPPenrose.MeanLinearTest
import JSPPenrose.MeanLargeScale

/-! The scale derivative of a directional average uses only first derivatives of the scalar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {w k : E → ℝ} (J : E ≃L[ℝ] E)

def along (w : E → ℝ) (u z : E) := fderiv ℝ w z u

lemma along_smooth (hw : ContDiff ℝ ∞ w) (u : E) : ContDiff ℝ ∞ (along w u) :=
  (hw.fderiv_right (by simp)).clm_apply contDiff_const

lemma weighted_split (hw : ContDiff ℝ ∞ w) (x v : E) (t : ℝ) :
    (∫ y, fderiv ℝ w (sample J x t y) (J (weight v y))) =
    rate (partialK v) w J x t + average kernel (along w (J v)) J x t := by
  have hh := (hw.continuous_fderiv (by simp)).comp (sample_cont J x t)
  have hi := weighted (partialK_smooth v).continuous (partialK_compact v) (hh.clm_apply J.continuous)
  have hi' := weighted kernel_smooth.continuous kernel_compact
    ((along_smooth hw (J v)).continuous.comp (sample_cont J x t))
  refine Eq.trans ?_ (integral_add hi hi')
  apply integral_congr_ae
  filter_upwards with y
  simp only [weight,map_add,map_smul,smul_eq_mul,along]

lemma slope_rate (hw : ContDiff ℝ ∞ w) (x v : E) (t : ℝ) :
    t * rate kernel (along w (J v)) J x t =
      -(∫ y, fderiv ℝ w (sample J x t y) (J (weight v y))) := by
  have h₁ := average_diff J kernel_smooth.continuous kernel_compact
    (along_smooth hw (J v)) x t
  have h₂ := (average_diff J (partialK_smooth v).continuous (partialK_compact v) hw x t).neg
  have he : (fun s : ℝ => s) * average kernel (along w (J v)) J x =
      -average (partialK v) w J x := funext fun s => average_derivative J hw x s v
  have h := (hasDerivAt_id' t).mul h₁
  rw [he] at h
  rw [weighted_split J hw]
  linarith only [h.unique h₂]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
