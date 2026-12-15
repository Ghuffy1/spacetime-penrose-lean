import JSPPenrose.MeanPointValue

/-! The change in the PDE coefficient times the solution vector is uniformly small on remote balls. -/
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

lemma far_ball (hx : z ∈ closedBall x (‖x‖ / 2)) : ‖x‖ / 2 ≤ ‖z‖ := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have h := norm_sub_norm_le x z
  rw [norm_sub_rev] at h
  linarith

lemma far_uniform {P : E → Prop} (h : ∀ᶠ z in cocompact E, P z) :
    ∀ᶠ x in cocompact E, ∀ z ∈ closedBall x (‖x‖/2), P z := by
  obtain ⟨R,_,hR⟩ := beyond h
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2*R)] with x hx
  exact fun z hz => hR z ((show R ≤ ‖x‖/2 by linarith).trans (far_ball hz))

include S in
lemma variable_error {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact E, ∀ z ∈ closedBall x (‖x‖/2),
      ‖(B z - B x) (V z)‖ ≤ δ / (‖x‖/2)^3 * ‖z-x‖ := by
  filter_upwards [far_uniform S.rates.regular,
    far_uniform (S.rates.slope.eventually_lt_const zero_lt_one),
    far_uniform ((vector_rate S).eventually_lt_const hd),
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx hh hv hp
  let a := ‖x‖/2
  have ha : 0 < a := half_pos hp
  let b := a * Real.sqrt a
  have hb : 0 < b := by unfold b; positivity
  have hb' (z : E) (hz : z ∈ closedBall x a) : b ≤ firstWeight z :=
    mul_le_mul (far_ball hz) (Real.sqrt_le_sqrt (far_ball hz)) (Real.sqrt_nonneg _) (norm_nonneg _)
  have h₁ (z : E) (hz : z ∈ closedBall x a) : ‖fderiv ℝ B z‖ ≤ 1 / b := by
    rw [le_div_iff₀ hb,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hb' z hz) (norm_nonneg _)).trans (hh z hz).le
  intro z hz
  have h₂ := (convex_closedBall x a).norm_image_sub_le_of_norm_fderiv_le
    hx h₁ (mem_closedBall_self ha.le) hz
  have h₃ : ‖V z‖ ≤ δ / b := by
    rw [le_div_iff₀ hb,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hb' z hz) (norm_nonneg _)).trans (hv z hz).le
  refine ((le_opNorm _ _).trans
    (mul_le_mul h₂ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₂))).trans_eq ?_
  have he : b^2 = a^3 := by unfold b; rw [mul_pow,Real.sq_sqrt ha.le]; ring
  change _ = δ / a^3 * _
  rw [← he]
  ring

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
