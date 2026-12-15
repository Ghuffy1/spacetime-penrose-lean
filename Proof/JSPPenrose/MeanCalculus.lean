import JSPPenrose.MeanLargeScale

/-! Integrate scale bounds by the ordinary and Cauchy mean value theorems. -/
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

variable {F D : ℝ → ℝ} {a b ε : ℝ} (hF : ∀ s, HasDerivAt F (D s) s)

include hF

lemma increment (hb : 0 < b) (h : ∀ t, 0 < t → t < b → ‖D t‖ ≤ ε) :
    ‖F b - F 0‖ ≤ ε * b := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D hb hc.continuousOn (fun z _ => hF z)
  rw [sub_zero,eq_div_iff hb.ne'] at he
  rw [← he,norm_mul,Real.norm_of_nonneg hb.le]
  exact mul_le_mul_of_nonneg_right (h t ht.1 ht.2) hb.le

lemma increment_inv (ha : 0 < a) (hb : a < b) (h : ∀ t, a ≤ t → ‖D t‖ ≤ ε / t^2) :
    ‖F b - F a‖ ≤ ε / a := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hF z).continuousAt
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun y : ℝ => y⁻¹) (-(s^2)⁻¹) s := by
    simpa only [inv_pow] using hasDerivAt_inv hs.ne'
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F D hb hc.continuousOn
    (fun z _ => hF z) (fun t => t⁻¹) (fun t => -(t^2)⁻¹)
    (fun z hz => (hd z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ha.trans hz.1))
  have h₁ := congrArg norm he
  have hp := ha.trans ht.1
  have hb' := ha.trans hb
  rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
    norm_sub_rev,Real.norm_of_nonneg (sub_nonneg.mpr (inv_anti₀ ha hb.le))] at h₁
  have hu := mul_le_mul (show a⁻¹ - b⁻¹ ≤ a⁻¹ from sub_le_self _ (by positivity))
    (h t ht.1.le) (norm_nonneg _) (inv_nonneg.mpr ha.le)
  rw [h₁] at hu
  field_simp at hu ⊢
  linarith

lemma tail (ha : 0 < a) (hl : Tendsto F atTop (𝓝 0))
    (h : ∀ t, a ≤ t → ‖D t‖ ≤ ε / t^2) : ‖F a‖ ≤ ε / a := by
  have ht := (hl.sub_const (F a)).norm
  rw [zero_sub,norm_neg] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop a] with b hb using increment_inv hF ha hb h

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
