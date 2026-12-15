import JSPPenrose.FeasibleChange

/-! Algebra of first parameter variations with a moving test point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Feasible.Change
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {z : S} {x : T}
  {F G : ℝ → S → ℝ} {a b : ℝ} {u : S → ℝ}


lemma base_limit (h : Change F z a) :
    Tendsto (fun p : ℝ × S => F 0 p.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z) (𝓝 (F 0 z)) :=
  h.base.tendsto.comp tendsto_snd

lemma unique (h : Change F z a) (k : Change F z b) : a = b :=
  tendsto_nhds_unique h.limit k.limit

lemma fixed (hu : ContinuousAt u z) : Change (fun _ => u) z 0 := by
  exact ⟨hu,by simpa only [sub_self,zero_div] using!
    (tendsto_const_nhds (x := (0:ℝ)) (f := ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z)))⟩

lemma const (c : ℝ) : Change (fun _ _ => c) z 0 := fixed continuousAt_const

lemma param : Change (fun s _ => s) z 1 := by
  refine ⟨continuousAt_const, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  simp only [sub_zero,div_self (ne_of_gt (show 0 < p.1 from hp))]

lemma congr (h : Change F z a) (e : a = b) : Change F z b := e ▸ h

lemma local_eq (h : Change F z a) (hz : F 0 =ᶠ[𝓝 z] G 0)
    (he : ∀ᶠ p in ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 z), F p.1 p.2 = G p.1 p.2) : Change G z a := by
  refine ⟨h.base.congr hz,h.limit.congr' ?_⟩
  filter_upwards [he,tendsto_snd.eventually hz] with p hp h0
  rw [hp,show F 0 p.2 = G 0 p.2 from h0]

lemma precomp {j : T → S} (h : Change F (j x) a) (k : ContinuousAt j x) :
    Change (fun s y => F s (j y)) x a :=
  ⟨h.base.comp k, h.limit.comp ((tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝 x)).prodMk
    (k.tendsto.comp tendsto_snd))⟩

lemma add (h : Change F z a) (k : Change G z b) : Change (fun s y => F s y + G s y) z (a+b) := by
  refine ⟨h.base.add k.base,(h.limit.add k.limit).congr ?_⟩
  intro p
  ring

lemma sub (h : Change F z a) (k : Change G z b) : Change (fun s y => F s y - G s y) z (a-b) := by
  refine ⟨h.base.sub k.base,(h.limit.sub k.limit).congr ?_⟩
  intro p
  ring

lemma mul (h : Change F z a) (k : Change G z b) :
    Change (fun s y => F s y * G s y) z (a * G 0 z + F 0 z * b) := by
  refine ⟨h.base.mul k.base,((h.limit.mul k.value).add (h.base_limit.mul k.limit)).congr ?_⟩
  intro p
  ring

end Robinson.Moments.Feasible.Change

end JSPPenrose.FixedProfileJet.ExhaustionData
