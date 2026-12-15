import JSPPenrose.TwistScaled

/-! Weighted first derivatives on the asymptotic end under products and smooth changes of variables. -/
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

def rootRadius (y : E) := Real.sqrt ‖y‖
def firstWeight (y : E) := ‖y‖ * rootRadius y

structure Falloff (f : E → F) (p : F) : Prop where
  regular : ∀ᶠ y in cocompact E, DifferentiableAt ℝ f y
  value : Tendsto (fun y => rootRadius y * ‖f y - p‖) (cocompact E) (𝓝 0)
  slope : Tendsto (fun y => firstWeight y * ‖fderiv ℝ f y‖) (cocompact E) (𝓝 0)

namespace Falloff
variable {f : E → F} {g : E → G} {p : F} {r : G} (A : Falloff f p)
include A

lemma limit : Tendsto f (cocompact E) (𝓝 p) := by
  have ht : Tendsto rootRadius (cocompact E) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_norm_cocompact_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (A.value.div_atTop ht).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with y hy
  rw [mul_div_cancel_left₀ _ hy.ne']

lemma prod (B : Falloff g r) : Falloff (fun y => (f y,g y)) (p,r) := by
  constructor
  · filter_upwards [A.regular,B.regular] with y hf hg using hf.prodMk hg
  · have ht := A.value.max B.value
    rw [max_self] at ht
    apply ht.congr'
    filter_upwards with y
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      mul_max_of_nonneg _ _ (show 0 ≤ rootRadius y from Real.sqrt_nonneg _)]
  have ht := A.slope.max B.slope
  rw [max_self] at ht
  apply ht.congr'
  filter_upwards [A.regular,B.regular] with y hf hg
  have hh : 0 ≤ firstWeight y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv,opNorm_prod,Prod.norm_def,
    mul_max_of_nonneg _ _ hh]

lemma comp {U : F → G} (h : ContDiffAt ℝ 1 U p) : Falloff (U ∘ f) (U p) := by
  obtain ⟨K,t,ht,hK⟩ := h.exists_lipschitzOnWith
  have hs := h.eventually (by simp)
  have hh : ∀ᶠ y in cocompact E, DifferentiableAt ℝ U (f y) := by
    filter_upwards [A.limit.eventually hs] with y hy
    exact hy.differentiableAt one_ne_zero
  constructor
  · filter_upwards [A.regular,hh] with y hy hv using hv.comp y hy
  · have h0 := A.value.const_mul (K:ℝ)
    rw [mul_zero] at h0
    apply squeeze_zero' _ _ h0
    · exact Eventually.of_forall fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    filter_upwards [A.limit.eventually ht] with y hy
    rw [Function.comp_apply,mul_left_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_left (hK.norm_sub_le hy (mem_of_mem_nhds ht)) (Real.sqrt_nonneg _)
  have hd := h.continuousAt_fderiv one_ne_zero
  have h0 := (hd.norm.tendsto.comp A.limit).mul A.slope
  rw [mul_zero] at h0
  have hp (y) : 0 ≤ firstWeight y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  apply squeeze_zero' _ _ h0
  · exact Eventually.of_forall fun y => mul_nonneg (hp _) (norm_nonneg _)
  filter_upwards [A.regular,hh] with y hy hv
  rw [fderiv_comp y hv hy,mul_left_comm _ (firstWeight y)]
  exact mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (hp _)

end Falloff
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
