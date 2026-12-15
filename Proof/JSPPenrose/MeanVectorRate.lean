import JSPPenrose.EndAnalyticData

/-! First order decay of the vector field and critical quadratic decay of the scalar equation error. -/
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

lemma eucl_norm (z : E) : ‖euclidean E z‖ = ‖z‖ :=
  innerSL_apply_norm ℝ z

lemma inverse_bound {b : G} (h : ‖b - euclidean E‖ ≤ 1/2) (y : E) :
    ‖y‖ ≤ 2 * ‖b y‖ := by
  have hb := (b - euclidean E).le_opNorm y
  rw [sub_apply] at hb
  have he := norm_sub_norm_le (euclidean E y) (b y)
  rw [norm_sub_rev,eucl_norm] at he
  linarith only [he,hb,mul_le_mul_of_nonneg_right h (norm_nonneg y)]

include S

lemma vector_rate :
    Tendsto (fun y => firstWeight y * ‖V y‖) (cocompact E) (𝓝 0) := by
  have h := S.limit.slope.mul_const 2
  rw [zero_mul] at h
  have hn (y) : 0 ≤ firstWeight y :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun y => mul_nonneg (hn _) (norm_nonneg _)
  have hs := tendsto_iff_norm_sub_tendsto_zero.mp S.rates.limit
  filter_upwards [hs.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),S.equation] with y hy he
  rw [← he,mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (inverse_bound hy.le _) (hn _)

lemma quadratic_rate :
    Tendsto (fun y => ‖y‖^2 * ‖fderiv ℝ w y - euclidean E (V y)‖) (cocompact E) (𝓝 0) := by
  have h := S.rates.value.mul (vector_rate S)
  rw [zero_mul] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  filter_upwards [S.equation] with y hy
  rw [← hy,← sub_apply]
  refine (mul_le_mul_of_nonneg_left ((B y - euclidean E).le_opNorm _) (sq_nonneg ‖y‖)).trans_eq ?_
  unfold firstWeight rootRadius
  have hh := Real.sq_sqrt (norm_nonneg y)
  linear_combination -‖y‖ * ‖B y - euclidean E‖ * ‖V y‖ * hh

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
