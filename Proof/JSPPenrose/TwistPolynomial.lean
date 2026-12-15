import JSPPenrose.TwistFalloff

/-! Pointwise power bounds of order greater than one half imply both weighted first-jet limits. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


namespace Robinson.Twist
open SmoothFlow SmoothInitialData ContinuousLinearMap
open scoped Develop.Instances
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 110000

local notation "E" => SpatialPoint
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Power (f : E → F) (p : F) (q : ℝ) : Prop where
  regular : ∀ᶠ y in cocompact E, DifferentiableAt ℝ f y
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in cocompact E, ‖f y - p‖ ≤ C * ‖y‖ ^ (-q) ∧
    ‖fderiv ℝ f y‖ ≤ C * ‖y‖ ^ (-(q+1))

theorem Power.falloff {f : E → F} {p : F} {q : ℝ} (h : Power f p q)
    (hq : 1/2 < q) : Falloff f p := by
  obtain ⟨C,_,hc⟩ := h.bounds
  have ht : Tendsto (fun y : E => C * ‖y‖ ^ (-(q - 1/2))) (cocompact E) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp
      (show Tendsto (fun z : E => ‖z‖) (cocompact E) atTop from tendsto_norm_cocompact_atTop)).const_mul C
  have hp : ∀ᶠ y in cocompact E, 0 < ‖y‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop _
  refine ⟨h.regular,?_,?_⟩
  · apply squeeze_zero' _ _ ht
    · exact Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    filter_upwards [hc,hp] with y hy hn
    refine (mul_le_mul_of_nonneg_left hy.1 (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_eq_rpow,mul_left_comm,← Real.rpow_add hn,
      show (1:ℝ)/2 + -q = -(q-1/2) by ring]
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall fun _ => mul_nonneg
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  filter_upwards [hc,hp] with y hy hn
  refine (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hn.le (Real.sqrt_nonneg _))).trans ?_
  rw [Real.sqrt_eq_rpow,mul_left_comm _ C,mul_assoc,← Real.rpow_add hn]
  rw [show -(q-1/2) = 1+(1/2 + -(q+1)) by ring,Real.rpow_add hn 1,Real.rpow_one]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
