import JSPPenrose.NullPower

/-! Estimates for the conformal constraint error and outward expansion on small positive levels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd

variable {a s t : ℝ}
local notation "p₀" => (-1/3:ℝ)

lemma weight_slope (ha : 0 < a) (hs : a ≤ s) :
    deriv (weight a) s < 0 ∧ deriv (weight a) s * s = p₀ * s ^ p₀ ∧
    deriv (deriv (weight a)) s * s = (p₀ - 1) * deriv (weight a) s := by
  have hp := ha.trans_le hs
  rw [weight_first ha (by linarith : a/2 < s),weight_second ha hs]
  refine ⟨mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hp _),?_,?_⟩
  · rw [mul_assoc,← Real.rpow_add_one hp.ne',sub_add_cancel]
  · rw [mul_assoc,mul_assoc,← Real.rpow_add_one hp.ne',sub_add_cancel]
    ring

lemma weight_bound (ha : 0 < a) (hs : a ≤ s) {L V K : ℝ}
    (hL : 59/10 ≤ L) (hV : V ≤ 41/10 * s) (hK : K ≤ 1/10) :
    deriv (weight a) s * L + deriv (deriv (weight a)) s * V +
      |deriv (weight a) s| * K ≤ 0 := by
  obtain ⟨h,_,h'⟩ := weight_slope ha hs
  have hpos : 0 ≤ deriv (deriv (weight a)) s := by
    apply nonneg_of_mul_nonneg_left _ (ha.trans_le hs)
    rw [h']
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) h.le
  rw [abs_of_neg h]
  linarith only [mul_le_mul_of_nonpos_left hL h.le,mul_le_mul_of_nonneg_left hV hpos,
    mul_le_mul_of_nonneg_left hK (neg_nonneg.mpr h.le),h,h']

lemma expansion_bound (ht : 0 < t) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ V H : ℝ, 0 < V → 39/10 * a ≤ V^2 → V*H ≤ 43/10 →
      (1+t*weight a a)*H + 4*t*(deriv (weight a) a * V) ≤ 0 := by
  have ht' := tendsto_rpow_neg_nhdsGT_zero (show p₀ < 0 by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),ht'.eventually (eventually_ge_atTop (6/t))]
    with a ha ha1 hb
  change 0 < a at ha
  intro V H hp hv hh
  obtain ⟨hs,ha',-⟩ := weight_slope ha le_rfl
  have h₁ : 0 ≤ weight a a := by
    rw [weight_eq ha (by linarith : a/2 < a)]
    apply sub_nonneg.mpr
    simpa using Real.rpow_le_rpow_of_exponent_ge ha (show a ≤ 1 from le_of_lt ha1)
      (show p₀ ≤ (0:ℝ) by norm_num)
  apply nonpos_of_mul_nonpos_right _ hp
  have hc := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+t*weight a a by positivity)
  have hd := mul_le_mul_of_nonpos_left hv (show 4*t*deriv (weight a) a ≤ 0 from
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le)
  rw [weight_eq ha (by linarith : a/2 < a)] at hc ⊢
  have hq : 6 ≤ a ^ p₀ * t := (div_le_iff₀ ht).mp hb
  linarith only [hc,hd,congrArg (fun z => t*z) ha',hq,ht]

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
