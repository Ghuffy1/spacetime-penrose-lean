import JSPPenrose.StripHorizontal

/-! Pick the metric tolerance and horizontal scale before choosing the two bands. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


structure StripAccuracy (C κ η ε : ℝ) : Prop where
  enlargement : 1 < C
  scale : 1 < κ
  delta : 0 < η
  error : 0 < ε
  small : ε < 1
  attached : κ^2 * (1+η)^2 ≤ C ^ 2
  original : κ^2 * κ^2 ≤ C ^ 2 * (1-ε)

namespace StripAccuracy

theorem choose {C : ℝ} (h : 1 < C) :
    ∃ κ η ε : ℝ, StripAccuracy C κ η ε := by
  have hc : 0 < C := zero_lt_one.trans h
  let κ := Real.sqrt (Real.sqrt C)
  have hs : 1 < Real.sqrt C := by nlinarith [Real.sq_sqrt hc.le,Real.sqrt_nonneg C]
  have hk : 1 < κ := by
    unfold κ
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg C),Real.sqrt_nonneg (Real.sqrt C)]
  refine ⟨κ,κ-1,1-C⁻¹,h,hk,by linarith,sub_pos.mpr (inv_lt_one_of_one_lt₀ h),
    sub_lt_self _ (inv_pos.mpr hc),?_,?_⟩
  · rw [add_sub_cancel,show κ^2 = _ from Real.sq_sqrt (Real.sqrt_nonneg C),← pow_two,
      Real.sq_sqrt hc.le]
    nlinarith
  · rw [sub_sub_cancel,show κ^2 = _ from Real.sq_sqrt (Real.sqrt_nonneg C),← pow_two,
      Real.sq_sqrt hc.le,pow_two,mul_assoc,mul_inv_cancel₀ hc.ne',mul_one]

variable {C κ η ε : ℝ} (h : StripAccuracy C κ η ε)
include h

theorem remote : 1 ≤ C ^ 2*(1-ε) :=
  (show (1:ℝ) ≤ κ^2*κ^2 by
    have hs : 1 ≤ κ^2 := by nlinarith [h.scale]
    exact one_le_mul_of_one_le_of_one_le hs hs).trans h.original

theorem left {x y : ℝ} (hx : 0 ≤ x) (he : (1+η)⁻¹^2 * x ≤ y) :
    κ^2 * x ≤ C ^ 2 * y := by
  have hp := h.delta
  have h₀ : 0 < 1+η := by linarith
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg C)
  refine le_trans ?_ hh
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h.attached) hx

theorem right {x y z : ℝ} (hy : 0 ≤ y) (h₁ : x ≤ κ^2 * y) (h₂ : (1-ε) * y ≤ z) :
    κ^2 * x ≤ C ^ 2 * z := by
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg κ)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h.original hy).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
end StripAccuracy

end JSPPenrose.FixedProfileJet.ExhaustionData
