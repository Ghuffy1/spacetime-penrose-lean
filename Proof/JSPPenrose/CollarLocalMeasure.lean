import JSPPenrose.HausdorffVolume

/-! A local area estimate with one common factor patches over a compact surface without any overlap factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal


variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem local_area_image {s : Set X} (hs : IsCompact s) {f : X → Y} {L : ℝ≥0}
    (hf : ∀ x ∈ s, ∃ u ∈ 𝓝 x, LipschitzOnWith L f u) :
    GeometricMeasure.ofDimension 2 Y (f '' s) ≤
      (L:ℝ≥0∞)^2 * GeometricMeasure.ofDimension 2 X s := by
  let μ := GeometricMeasure.ofDimension 2 X
  let ν := GeometricMeasure.ofDimension 2 Y
  let a := (L:ℝ≥0∞)^2
  let P : Set X → Prop := fun K => ∃ U : Set X, K ⊆ U ∧ IsOpen U ∧
    ∀ A ⊆ U, ν (f '' A) ≤ a * μ A
  have h : P s := by
    apply hs.induction_on (p:=P)
    · refine ⟨∅,Subset.rfl,isOpen_empty,?_⟩
      intro A ha
      rw [subset_empty_iff.mp ha,image_empty,measure_empty,measure_empty,mul_zero]
    · rintro _ _ h ⟨U,hU,h₁,h₂⟩
      exact ⟨U,h.trans hU,h₁,h₂⟩
    · rintro _ _ ⟨U,hU,h₁,h₂⟩ ⟨V,hV,h₃,h₄⟩
      refine ⟨U ∪ V,union_subset_union hU hV,h₁.union h₃,?_⟩
      intro A ha
      have he : f '' A = f '' (A ∩ U) ∪ f '' (A \ U) := by
        rw [← image_union,inter_union_sdiff]
      rw [he]
      refine (measure_union_le _ _).trans ((add_le_add (h₂ _ inter_subset_right)
        (h₄ (A \ U) (fun x hx => (ha hx.1).resolve_left hx.2))).trans_eq ?_)
      rw [← mul_add,measure_inter_add_sdiff A h₁.measurableSet]
    · intro x hx
      obtain ⟨u,hu,hl⟩ := hf x hx
      obtain ⟨v,hvu,hv,hxv⟩ := mem_nhds_iff.mp hu
      refine ⟨v,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hxv),v,Subset.rfl,hv,?_⟩
      intro A ha
      simpa only [ENNReal.rpow_natCast] using
        GeometricMeasure.lipschitzOn_image_le 2 (hl.mono (ha.trans hvu))
  obtain ⟨_,hu,_,h'⟩ := h
  exact h' s hu

end JSPPenrose.FixedProfileJet.ExhaustionData
