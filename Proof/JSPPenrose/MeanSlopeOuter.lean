import JSPPenrose.MeanSlopeCancellation

/-! Control of the directional average at the quarter-radius scale using the scalar coefficient. -/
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

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}
  (S : ScalarEnd w V B m)

variable (D : Difference m w V f U)

include D

lemma decay_on_ball {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact E, ∀ z ∈ closedBall x (‖x‖/2), ‖f z‖ ≤ 2*δ / ‖x‖ := by
  have hh := D.limit.norm
  rw [norm_zero] at hh
  filter_upwards [far_uniform (hh.eventually_lt_const hd),
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx hp
  intro z hz
  have he : ‖‖z‖ * f z‖ < δ := hx z hz
  rw [norm_mul,Real.norm_of_nonneg (norm_nonneg _)] at he
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right (far_ball hz) (norm_nonneg (f z))]

lemma outer_slope {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact E, ∀ J : E ≃L[ℝ] E, Short J → ∀ v : E, ‖v‖ ≤ 2 →
      ‖average kernel (along f (J v)) J x (‖x‖/4)‖ ≤ size * (8*δ / ‖x‖^2) := by
  filter_upwards [decay_on_ball D hd,tendsto_norm_cocompact_atTop.eventually_gt_atTop 0]
    with x hx hp
  intro J hJ v hv
  have ht : 0 < ‖x‖/4 := by positivity
  have hh : ‖average (partialK v) f J x (‖x‖/4)‖ ≤ size * (2*δ / ‖x‖) := by
    apply enveloped (by positivity)
    · intro y hy
      rw [norm_mul]
      have hb : sample J x (‖x‖/4) y ∈ closedBall x (‖x‖/2) := by
        rw [mem_closedBall,dist_eq_norm]
        exact (displacement J hJ ht x hy).trans_eq (by ring)
      exact mul_le_mul (partial_le hv _) (hx _ hb) (norm_nonneg _) (envelope_nonneg _)
    intro y hy
    rw [partialK_out v hy,zero_mul]
  apply le_of_mul_le_mul_left _ ht
  have he : ‖x‖/4 * average kernel (along f (J v)) J x (‖x‖/4) =
      -average (partialK v) f J x (‖x‖/4) := average_derivative J D.smooth x _ v
  have he' := congrArg norm he
  rw [norm_mul,Real.norm_of_nonneg ht.le,norm_neg] at he'
  rw [he']
  refine hh.trans_eq ?_
  field_simp
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
