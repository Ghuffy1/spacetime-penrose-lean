import JSPPenrose.CollarStrip

/-! The strip deformation is injective, is locally a product along the full closed half near the strip, and preserves open sets there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {Ω : Set M} {g : ℝ → ℝ} {κ : ℝ}

variable (A : CollarStrip Ω X) {p : M}

theorem CollarStrip.move_injective (h : StripMap A.B A.d κ g) :
    Function.Injective (A.move g) := by
  intro p q he
  by_cases hp : p ∈ A.band
  · by_cases hq : q ∈ A.band
    · have hev := congrArg A.e he
      rw [A.move_in hp,A.move_in hq,A.e.right_inv (A.box (A.move_mem h hp)),
        A.e.right_inv (A.box (A.move_mem h hq))] at hev
      exact A.e.injOn (A.mem_iff.mp hp).1 (A.mem_iff.mp hq).1
        (Prod.ext (h.increasing.injective (Prod.mk.inj hev).1) (Prod.mk.inj hev).2)
    rw [A.move_out hq] at he
    exact (hq (he ▸ A.move_band h hp)).elim
  rw [A.move_out hp] at he
  by_cases hq : q ∈ A.band
  · exact (hp (he.symm ▸ A.move_band h hq)).elim
  rwa [A.move_out hq] at he

theorem CollarStrip.move_germ (h : StripMap A.B A.d κ g)
    (hp : p ∈ closure Ω) (ha : p ∈ A.band) :
    A.move g =ᶠ[𝓝 p] A.e.symm ∘ Prod.map g (id : X → X) ∘ A.e := by
  have hs := (A.mem_iff.mp ha).1
  filter_upwards [A.e.open_source.mem_nhds hs, (A.e.continuousAt hs).fst.eventually_const_lt
    (A.room p hp hs)] with x hx hl
  by_cases hr : (A.e x).1 ≤ A.d
  · exact A.move_in (A.mem_iff.mpr ⟨hx,hl.le,hr⟩)
  have hn : x ∉ A.band := fun hx => hr (A.mem_iff.mp hx).2.2
  change A.move g x = A.e.symm (g (A.e x).1,(A.e x).2)
  rw [A.move_out hn,h.right _ (le_of_not_ge hr),Prod.mk.eta,A.e.left_inv hx]

variable [T2Space M] [CompactSpace X]

theorem CollarStrip.move_out_germ (ha : p ∉ A.band) : A.move g =ᶠ[𝓝 p] id := by
  filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds ha] with x hx
  exact A.move_out hx

theorem CollarStrip.move_open (h : StripMap A.B A.d κ g)
    {U : Set M} (hu : U ⊆ Ω) (ho : IsOpen U) : IsOpen (A.move g '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  have H : A.move g '' U ∈ Filter.map (A.move g) (𝓝 p) := Filter.image_mem_map (ho.mem_nhds hp)
  by_cases ha : p ∈ A.band
  · have he := A.move_germ h (subset_closure (hu hp)) ha
    rw [Filter.map_congr he,← Filter.map_map,← Filter.map_map,
      A.e.map_nhds_eq (A.mem_iff.mp ha).1] at H
    have hv := (isOpenMap_iff_nhds_le.mp (h.open_prod (X:=X))) (A.e p)
    have ht := (Filter.map_mono (m:=A.e.symm) hv) H
    rw [he.eq_of_nhds]
    exact (A.e.symm.map_nhds_eq (A.box (A.move_mem h ha))) ▸ ht
  · have he := A.move_out_germ (g:=g) ha
    rw [Filter.map_congr he,Filter.map_id] at H
    rwa [A.move_out ha]

end JSPPenrose.FixedProfileJet.ExhaustionData
