import JSPPenrose.CutTotal

/-! A vanishing relative mismatch transfers a finite flux limit to the total cost. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts

lemma relative_limit {T P : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto P atTop (𝓝 a))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, |T n - P n| ≤ δ * T n) :
    Tendsto T atTop (𝓝 a) := by
  let B := 2 * (|a| + 1)
  have hp : 0 < B := by unfold B; positivity
  have hb : ∀ᶠ n in atTop, T n ≤ B := by
    have ha : a < |a| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
    filter_upwards [h (1/2) (by norm_num),ht.eventually (gt_mem_nhds ha)] with n hn hn'
    unfold B
    linarith [(abs_le.mp hn).2]
  have he : Tendsto (fun n => T n - P n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (ε / (2 * B)) (by positivity),hb] with n hn hn'
    rw [Real.dist_eq,sub_zero]
    refine hn.trans_lt ((mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ ε / (2*B))).trans_lt ?_)
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε hp]
  simpa using he.add ht


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
