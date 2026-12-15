import JSPPenrose.FeasibleStrong

/-! Uniform one-sided changes and strict inequalities near the zero set of a constraint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Feasible
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {z : S}
  {F G : ℝ → S → ℝ} {a b : ℝ}

/-- The parameter and the test point vary jointly. -/
structure Change (F : ℝ → S → ℝ) (z : S) (a : ℝ) : Prop where
  base : ContinuousAt (F 0) z
  limit : Tendsto (fun u : ℝ × S => (F u.1 u.2 - F 0 u.2) / u.1)
    ((𝓝[>] 0) ×ˢ 𝓝 z) (𝓝 a)

namespace Change

theorem value (h : Change F z a) :
    Tendsto (fun u : ℝ × S => F u.1 u.2) ((𝓝[>] 0) ×ˢ 𝓝 z) (𝓝 (F 0 z)) := by
  have ht : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hh := (h.limit.mul ht).add (h.base.tendsto.comp (tendsto_snd (f := 𝓝[>] (0:ℝ))))
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply,div_mul_cancel₀ _ (ne_of_gt (show 0 < u.1 from hu)),sub_add_cancel]

theorem strict (h : Change F z a) (hn : ∀ᶠ y in 𝓝 z, 0 ≤ F 0 y)
    (ha : F 0 z = 0 → 0 < a) :
    ∀ᶠ u : ℝ × S in ((𝓝[>] 0) ×ˢ 𝓝 z), 0 < F u.1 u.2 := by
  rcases hn.self_of_nhds.eq_or_lt with he | hp
  · filter_upwards [h.limit.eventually_const_lt (ha he.symm),tendsto_snd.eventually hn,
      tendsto_fst.eventually self_mem_nhdsWithin] with u hu hm ht
    have hm' := (div_pos_iff_of_pos_right (show 0 < u.1 from ht)).mp hu
    exact hm.trans_lt (sub_pos.mp hm')
  exact h.value.eventually_const_lt hp

theorem uniform {K : Set S} (hK : IsCompact K) {A : S → ℝ}
    (h : ∀ z ∈ K, Change F z (A z))
    (hn : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, 0 ≤ F 0 y)
    (ha : ∀ z ∈ K, F 0 z = 0 → 0 < A z) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ K, 0 < F s z := by
  have hu : {u : ℝ × S | 0 < F u.1 u.2} ∈ ((𝓝[>] (0:ℝ)) ×ˢ 𝓝ˢ K) :=
    hK.mem_prod_nhdsSet_of_forall fun z hz => (h z hz).strict (hn z hz) (ha z hz)
  exact (show ∀ᶠ u : ℝ × S in ((𝓝[>] (0:ℝ)) ×ˢ 𝓝ˢ K), 0 < F u.1 u.2 from hu).curry.mono
    fun _ h' => h'.self_of_nhdsSet

end Change
end Robinson.Moments.Feasible

end JSPPenrose.FixedProfileJet.ExhaustionData
