import JSPPenrose.NullBallSpec

/-! A smooth truncation of the inverse cube root with the exact first and second derivatives on the retained interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd

variable {a s t : ℝ}
local notation "p₀" => (-1/3:ℝ)

def weight (a s : ℝ) := Real.smoothTransition (4*s/a-1) * (s ^ p₀ - 1)

lemma weight_smooth (ha : 0 < a) : ContDiff ℝ ∞ (weight a) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : 0 < s
  · have ht : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4*t/a-1)) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const a).sub contDiff_const)
    exact ht.contDiffAt.mul ((contDiffAt_id.rpow_const_of_ne hs.ne').sub contDiffAt_const)
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show s < a/4 by linarith)] with t ht
  rw [weight,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one ha).mpr (by linarith))),zero_mul]

lemma weight_nonneg (ha : 0 < a) (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ weight a s := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,weight,mul_zero,zero_div,Real.smoothTransition.zero_of_nonpos (by norm_num),zero_mul]
  have hle := Real.rpow_le_rpow_of_exponent_ge h hs.2 (show p₀ ≤ (0:ℝ) by norm_num)
  rw [Real.rpow_zero] at hle
  exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hle)

lemma weight_one (a : ℝ) : weight a 1 = 0 := by simp [weight]

lemma weight_eq (ha : 0 < a) (hs : a/2 < s) : weight a s = s ^ p₀ - 1 := by
  rw [weight,Real.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr ((le_div_iff₀ ha).mpr (by linarith))),one_mul]

lemma weight_first (ha : 0 < a) (hs : a/2 < s) :
    deriv (weight a) s = p₀ * s ^ (p₀ - 1) := by
  have h : 0 < s := by linarith
  apply HasDerivAt.deriv
  apply ((Real.hasDerivAt_rpow_const (p:=p₀) (Or.inl h.ne')).sub_const 1).congr_of_eventuallyEq
  exact (lt_mem_nhds hs).mono fun _ hx => weight_eq ha hx

lemma weight_second (ha : 0 < a) (hs : a ≤ s) :
    deriv (deriv (weight a)) s = p₀ * ((p₀ - 1) * s ^ (p₀ - 1 - 1)) := by
  have h := ha.trans_le hs
  apply HasDerivAt.deriv
  apply ((Real.hasDerivAt_rpow_const (p:=p₀-1) (Or.inl h.ne')).const_mul p₀).congr_of_eventuallyEq
  exact (lt_mem_nhds (show a/2 < s by linarith)).mono fun _ hx => weight_first ha hx

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
