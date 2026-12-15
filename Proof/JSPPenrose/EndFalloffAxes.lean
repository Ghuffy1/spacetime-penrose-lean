import JSPPenrose.TwistOriginalDecay

/-! Preservation of critical little-o bounds by linear end coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist
open SmoothFlow SmoothInitialData ContinuousLinearMap
open scoped Develop.Instances
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma tends_axes (J : E ≃L[ℝ] E) : Tendsto J (cocompact E) (cocompact E) :=
  J.toHomeomorph.map_cocompact.le

lemma Falloff.pre {f : E → F} {p : F} (A : Falloff f p) (J : E ≃L[ℝ] E) :
    Falloff (f ∘ J) p := by
  let a := ‖J.symm.toContinuousLinearMap‖
  let b := ‖J.toContinuousLinearMap‖
  have h := tends_axes J
  have hr (y : E) : ‖y‖ ≤ a * ‖J y‖ := by
    have ha := J.symm.toContinuousLinearMap.le_opNorm (J y)
    change ‖J.symm (J y)‖ ≤ _ at ha
    rwa [J.symm_apply_apply] at ha
  have hs (y : E) : rootRadius y ≤ Real.sqrt a * rootRadius (J y) := by
    simpa only [rootRadius,Real.sqrt_mul (show 0 ≤ a from norm_nonneg _)] using
      Real.sqrt_le_sqrt (hr y)
  constructor
  · filter_upwards [h.eventually A.regular] with y hy using hy.comp y J.differentiableAt
  · have ht := (A.value.comp h).const_mul (Real.sqrt a)
    rw [mul_zero] at ht
    apply squeeze_zero' _ _ ht
    · exact Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    filter_upwards with y
    simp only [Function.comp_apply]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs y) (norm_nonneg _)
  have ht := (A.slope.comp h).const_mul (a * Real.sqrt a * b)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall fun _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  filter_upwards [h.eventually A.regular] with y hy
  rw [fderiv_comp y hy J.differentiableAt,J.fderiv]
  calc
    _ ≤ (a * ‖J y‖ * (Real.sqrt a * rootRadius (J y))) * (‖fderiv ℝ f (J y)‖ * b) :=
      mul_le_mul (mul_le_mul (hr y) (hs y) (Real.sqrt_nonneg _)
        ((norm_nonneg _).trans (hr y))) (opNorm_comp_le _ _) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hr y)) ((Real.sqrt_nonneg _).trans (hs y)))
    _ = _ := by simp only [Function.comp_apply,firstWeight]; ring

lemma Falloff.linear {f : E → F} {p : F} (A : Falloff f p) :
    Tendsto (fun y => ‖y‖ • fderiv ℝ f y) (cocompact E) (𝓝 0) := by
  have ht : Tendsto rootRadius (cocompact E) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_norm_cocompact_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (A.slope.div_atTop ht).congr'
  filter_upwards [ht.eventually_gt_atTop 0] with y hy
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),firstWeight]
  field_simp

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
