import JSPPenrose.BorelScale

/-! Choosing each normal dilation large enough to bound the lower derivatives by a geometric series. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow.Face.Jets
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Face E) {f g : E → F} {x : E}


lemma power_estimate {C r B ε : ℝ} {k n : ℕ} (hk : k < n) (hC : 0 ≤ C)
    (hB : 1 ≤ B) (hr : 1 ≤ r) (he : 0 < ε) (hu : C * B ^ n / ε ≤ r) :
    (r ^ n)⁻¹ * (C * (B * r)^k) ≤ ε := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hq : 0 < B := zero_lt_one.trans_le hB
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_pow,← mul_assoc]
  calc
    _ ≤ (C * B ^ n) * r^k := by gcongr
    _ ≤ (r * ε) * r^k := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hu) (by positivity)
    _ = ε * r^(k+1) := by ring
    _ ≤ ε * r^n := by gcongr; exact hk

theorem weights {u : ℕ → E → F}
    (hf : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n)) :
    ∃ (r : ℕ → ℝ) (v : ℕ → ℕ → ℝ), (∀ n, 1 ≤ r n) ∧ (∀ k, Summable (v k)) ∧
      ∀ k n x, ‖iteratedFDeriv ℝ k (rescale A n (r n) (u n)) x‖ ≤ v k n := by
  choose C hC hb using fun n k => (hc n).exists_bound_iteratedFDeriv (hf n) k
  let ε (n : ℕ) := (1/2 : ℝ) ^ n
  let r (n : ℕ) := max 1 (C n n * cost A ^ n / ε n)
  have hr (n : ℕ) : 1 ≤ r n := le_max_left _ _
  let v (k n : ℕ) := if k < n then ε n else (r n ^ n)⁻¹ * (C n k * (cost A * r n)^k)
  refine ⟨r,v,hr,fun k => ?_,fun k n x => ?_⟩
  · have he : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded_eventually_nat he ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [show v k n = ε n from ite_eq_left hn,Real.norm_of_nonneg (by unfold ε; positivity)]
  · unfold v
    split_ifs with hk
    · exact (scale_estimate A (hf n) n k (hr n) (hC n n) (hb n n k hk.le) x).trans
        (power_estimate hk (hC n n) (cost_one A) (hr n) (by unfold ε; positivity) (le_max_right _ _))
    exact scale_estimate A (hf n) n k (hr n) (hC n k) (hb n k k le_rfl) x

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
