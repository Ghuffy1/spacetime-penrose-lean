import JSPPenrose.MeanSlopeCancellation

/-! The small remainder controls the derivative of the directional averages in all normalized directions. -/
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

include S D

lemma slope_uniform {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in cocompact E, ∀ J : E ≃L[ℝ] E, Short J → Matches J (B x) →
      ∀ t, 0 < t → 4*t ≤ ‖x‖ → ∀ v : E, ‖v‖ ≤ 2 →
      ‖rate kernel (along f (J v)) J x t‖ ≤ size * (4 * δ / ‖x‖^3) := by
  filter_upwards [slope_error (B := B) D,freeze S D.value D.field hd,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x he hh hx
  intro J hJ hB t ht hr v hv
  apply le_of_mul_le_mul_left _ ht
  rw [show t * ‖rate kernel (along f (J v)) J x t‖ =
      ‖t * rate kernel (along f (J v)) J x t‖ by rw [norm_mul,Real.norm_of_nonneg ht.le],
    he J hJ hB t ht hr v,norm_neg,mul_left_comm t size]
  apply enveloped (by positivity)
  · intro y hy
    have hd' := displacement J hJ ht x hy
    have hs : sample J x t y ∈ closedBall x (‖x‖/2) := by
      rw [mem_closedBall,dist_eq_norm]
      linarith
    have h₁ := (hh _ hs).trans (mul_le_mul_of_nonneg_left hd' (by positivity))
    have h₂ := (hJ (weight v y)).trans
      (mul_le_mul_of_nonneg_left (weight_le hv y) (by norm_num))
    refine (le_opNorm _ _).trans ((mul_le_mul h₁ h₂ (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
    ring
  · intro y hy
    simp only [weight_zero v hy,map_zero]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
