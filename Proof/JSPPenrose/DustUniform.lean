import JSPPenrose.FeasibleChange

/-! Uniform vanishing of a regularized error when its coefficient vanishes on the zero set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Dust
variable {Y : Type*} [TopologicalSpace Y] {m B : Y → ℝ} {C : Set Y} {x : Y}

lemma damp (hm : Continuous m) (hn : ∀ y, 0 ≤ m y) (hb : Continuous B)
    (h : m x = 0 → B x = 0) : Tendsto (fun r : ℝ × Y => r.1 / (m r.2 + r.1) * B r.2)
      ((𝓝[>] 0) ×ˢ 𝓝 x) (𝓝 0) := by
  have he : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hc := (hb.tendsto x).comp (tendsto_snd (f := 𝓝[>] (0:ℝ)))
  by_cases hx : m x = 0
  · rw [h hx] at hc
    have hnorm := hc.norm
    rw [norm_zero] at hnorm
    apply squeeze_zero_norm' _ hnorm
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with r hr
    have ht : 0 < r.1 := hr
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (div_pos ht (add_pos_of_nonneg_of_pos (hn _) ht))]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
      (le_add_of_nonneg_left (hn _)) (add_nonneg (hn _) ht.le))
  have hv := ((hm.tendsto x).comp (tendsto_snd (f := 𝓝[>] (0:ℝ)))).add he
  simpa only [zero_div,zero_mul,Pi.div_apply,Function.comp_apply] using! (he.div hv (by simpa using hx)).mul hc

theorem uniform (hm : Continuous m) (hn : ∀ y, 0 ≤ m y) (hb : Continuous B)
    (hC : IsCompact C) (h : ∀ y ∈ C, m y = 0 → B y = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ y ∈ C, ε / (m y + ε) * B y < a := by
  have hu : ∀ᶠ r : ℝ × Y in ((𝓝[>] 0) ×ˢ 𝓝ˢ C), r.1 / (m r.2 + r.1) * B r.2 < a :=
    hC.mem_prod_nhdsSet_of_forall fun y hy => (damp hm hn hb (h y hy)).eventually_lt_const ha
  exact hu.curry.mono fun _ h' => h'.self_of_nhdsSet

end Robinson.Moments.Dust

end JSPPenrose.FixedProfileJet.ExhaustionData
