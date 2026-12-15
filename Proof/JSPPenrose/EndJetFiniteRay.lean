import JSPPenrose.EndJetRay

/-! Estimate the jet on an arbitrary finite part of an outgoing ray by a maximum on that part, absorbing the Hessian contribution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


namespace Window
variable (H : Window F r ε)
include H


lemma positive {y : E} (hy : r ≤ ‖y‖) : 0 < ‖y‖ :=
  zero_lt_one.trans_le (H.radius.trans hy)

lemma diff (hy : r ≤ ‖y‖) : DifferentiableAt ℝ F y :=
  (H.regular y hy).differentiableAt (by simp)

lemma second (hy : r ≤ ‖y‖) : DifferentiableAt ℝ (D F) y :=
  ((H.regular y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

lemma size_cont (hy : r ≤ ‖y‖) : ContinuousAt (size F) y :=
  (((H.diff hy).continuousAt.norm.div continuousAt_id.norm
    (H.positive hy).ne').add (H.second hy).continuousAt.norm)

lemma variation (hx : r ≤ ‖x‖) (L : Ray x v) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (ha : ∀ s ∈ Icc 0 t, size F (x+s • v) ≤ A) :
    ‖D F (x+t • v) - D F x‖ ≤ 8 * (ε * A) / Real.sqrt ‖x‖ := by
  apply L.controlled (H.positive hx) ht (mul_nonneg H.small.le hA)
    (fun s hs => H.second (hx.trans (L.beyond hs.1)))
  intro s hs
  have h := hx.trans (L.beyond hs.1)
  exact (H.hessian _ h).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ha s hs) H.small.le) (scale_pos (H.positive h)).le)

lemma growth (hx : r ≤ ‖x‖) (L : Ray x v) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (ha : ∀ s ∈ Icc 0 t, ‖D F (x+s • v)‖ ≤ A) :
    size F (x+t • v) ≤ ‖F x‖ / ‖x‖ + 2 * A := by
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) := along (x := x) (v := v) (s := s)
    (H.diff (hx.trans (L.beyond hs.1)))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => F (x+s • v))
    (fun s hs => (hf s hs).hasDerivWithinAt) (C := A)
    (fun s hs => ((D F (x+s • v)).le_opNorm v).trans
      (by rw [L.unit,mul_one]; exact ha s (Ico_subset_Icc_self hs))) t (right_mem_Icc.mpr ht)
  simp only [zero_smul,add_zero,sub_zero] at hh
  have h := norm_le_norm_sub_add (F (x+t • v)) (F x)
  have hl := L.beyond ht
  have hp := H.positive hx
  have hq := hp.trans_le hl
  have he := mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (L.lower ht)) hA
  have hc := mul_le_mul_of_nonneg_left hl (div_nonneg (norm_nonneg (F x)) hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at hc
  unfold size
  rw [show ‖F x‖ / ‖x‖ + 2*A = (‖F x‖ / ‖x‖ + A) + A by ring]
  exact add_le_add ((div_le_iff₀ hq).mpr (by linarith only [hh,h,he,hc]))
    (ha _ (right_mem_Icc.mpr ht))

lemma ray_max (hx : r ≤ ‖x‖) (L : Ray x v) (ht : 0 ≤ t)
    (he : ε ≤ 1 / 32) :
    size F (x+t • v) ≤ 4 * size F x := by
  have hc : ContinuousOn (fun s : ℝ => size F (x+s • v)) (Icc 0 t) := fun s hs =>
    ((H.size_cont (hx.trans (L.beyond hs.1))).comp (f := fun a : ℝ => x+a • v)
      (show ContinuousAt (fun a : ℝ => x+a • v) s from by fun_prop)).continuousWithinAt
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  let A := size F (x+b • v)
  have hA : 0 ≤ A := size_nonneg _ _
  have hg (s : ℝ) (hs : s ∈ Icc 0 b) : ‖D F (x+s • v)‖ ≤ ‖D F x‖ + A/4 := by
    have hd := H.variation hx L hs.1 hA
      (fun u hu => hmax (show u ∈ Icc 0 t from ⟨hu.1,hu.2.trans (hs.2.trans hb.2)⟩))
    have ha : 1 ≤ Real.sqrt ‖x‖ := Real.one_le_sqrt.mpr (H.radius.trans hx)
    have hw := div_le_self (show 0 ≤ 8 * (ε * A) from by have := H.small; positivity) ha
    linarith only [hd,hw,mul_le_mul_of_nonneg_right he hA,
      norm_le_norm_sub_add (D F (x+s • v)) (D F x)]
  have h₀ : A ≤ ‖F x‖ / ‖x‖ + 2 * (‖D F x‖ + A/4) := H.growth hx L hb.1 (by positivity) hg
  have hz : size F (x+t • v) ≤ A := hmax (right_mem_Icc.mpr ht)
  apply hz.trans
  rw [size]
  linarith only [h₀,div_nonneg (norm_nonneg (F x)) (norm_nonneg x)]

end Window
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
