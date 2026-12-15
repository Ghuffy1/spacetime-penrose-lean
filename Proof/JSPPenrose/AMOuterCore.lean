import JSPPenrose.AMOuterSingleEnd

/-! On a connected Hausdorff manifold a nonempty compact core captures at least one
side of each sufficiently broad coordinate annulus. No decay is needed for the
converse implication concerning the number of ends. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace JSPPenrose.AsymptoticEnd

open Manifold Set Metric
open scoped Topology ContDiff Manifold

variable {X : Type*} [TopologicalSpace X]

private lemma same_component {K Q L A B : Set X}
    (hQ : IsClosed Q) (hK : K ⊆ Q) (hq : Q ⊆ L)
    (ha : IsPreconnected A) (hb : IsPreconnected B)
    (hfa : Disjoint A (frontier Q)) (hfb : Disjoint B (frontier Q))
    (hone : (Q ∩ (A ∪ B)).Nonempty) (hcover : Lᶜ ⊆ A ∪ B) :
    ∀ x ∉ L, ∀ y ∉ L, y ∈ connectedComponentIn Kᶜ x := by
  have ht {A : Set X} (hc : IsPreconnected A) (hf : Disjoint A (frontier Q))
      {x : X} (hx : x ∉ L) (hA : x ∈ A) : A ⊆ connectedComponentIn Kᶜ x := by
    rcases preconnected_subset_or_compl_of_disjoint_frontier hQ hc hf with h|h
    · exact (hx (hq (h hA))).elim
    exact hc.subset_connectedComponentIn hA (h.trans (compl_subset_compl.mpr hK))
  have hs {A : Set X} (hc : IsPreconnected A) (hf : Disjoint A (frontier Q))
      {z : X} (hz : z ∈ Q) (hA : z ∈ A) : A ⊆ L := by
    rcases preconnected_subset_or_compl_of_disjoint_frontier hQ hc hf with h|h
    · exact h.trans hq
    exact (h hA hz).elim
  intro x hx y hy
  obtain ⟨z,hz,hz'⟩ := hone
  rcases hz' with h|h
  · have h' := hs ha hfa hz h
    have hx' := (hcover hx).resolve_left fun hx' => hx (h' hx')
    exact ht hb hfb hx hx' ((hcover hy).resolve_left fun hy' => hy (h' hy'))
  have h' := hs hb hfb hz h
  have hx' := (hcover hx).resolve_right fun hx' => hx (h' hx')
  exact ht ha hfa hx hx' ((hcover hy).resolve_right fun hy' => hy (h' hy'))

variable [T2Space X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (e : AsymptoticEnd X)

theorem atMostOneEnd_of_compactSet_nonempty (hcore : e.compactSet.Nonempty) :
    AtMostOneEnd X := by
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  intro K hK
  obtain ⟨Q,hQ,hQ',_⟩ := exists_compact_between
    (e.compactSet_isCompact.union hK) isOpen_univ (subset_univ _)
  have hq : K ⊆ Q := fun _ hx => interior_subset (hQ' (Or.inr hx))
  have hqi : e.compactSet ⊆ interior Q := fun _ hx => hQ' (Or.inl hx)
  have hs : frontier Q ⊆ e.chart.source := by
    rw [e.chart_source]
    exact fun _ hx hc => hx.2 (hqi hc)
  have hf := hQ.of_isClosed_subset isClosed_frontier hQ.isClosed.frontier_subset
  have hc := hf.image_of_continuousOn (e.chart.continuousOn.mono hs)
  obtain ⟨a,ha,ha'⟩ := hc.exists_forall_le' continuous_norm.continuousOn
    (a := e.radius) (by
      rintro _ ⟨x,hx,rfl⟩
      have h := e.chart.map_source (hs hx)
      rwa [e.chart_target] at h)
  obtain ⟨b,hb⟩ := hc.bddAbove_image continuous_norm.continuousOn
  let V := {v : SpatialPoint | a ≤ ‖v‖ ∧ ‖v‖ ≤ max a b}
  let W := {v : SpatialPoint | e.radius < ‖v‖ ∧ ‖v‖ < a}
  let H := e.chart.symm '' V
  let A := e.chart.symm '' W
  let B := e.outerTail (max a b)
  have hv : V ⊆ e.chart.target := by
    rw [e.chart_target]
    exact fun _ hx => ha.trans_le hx.1
  have hw : W ⊆ e.chart.target := by
    rw [e.chart_target]
    exact fun _ hx => hx.1
  have hh : IsCompact H := (isCompact_norm_band a (max a b)).image_of_continuousOn
    (e.chart.continuousOn_symm.mono hv)
  have hu : H ⊆ e.compactSetᶜ := by
    rw [← e.chart_source]
    rintro _ ⟨v,hv',rfl⟩
    exact e.chart.map_target (hv hv')
  have ha0 : IsPreconnected A :=
    (isPreconnected_norm_annulus e.radius a e.radius_pos.le).image e.chart.symm
      (e.chart.continuousOn_symm.mono hw)
  have hb0 : IsPreconnected B := e.outerTail_isPreconnected (ha.le.trans (le_max_left _ _))
  have hfa : Disjoint A (frontier Q) := by
    apply disjoint_left.mpr
    rintro _ ⟨v,hv',rfl⟩ h'
    have h := ha' _ ⟨_,h',rfl⟩
    rw [e.chart.right_inv (hw hv')] at h
    exact hv'.2.not_ge h
  have hfb : Disjoint B (frontier Q) := by
    apply disjoint_left.mpr
    rintro _ ⟨v,hv',rfl⟩ h'
    have ht : v ∈ e.chart.target := by
      rw [e.chart_target]
      exact (ha.trans_le (le_max_left _ _)).trans hv'
    have h : ‖e.chart (e.chart.symm v)‖ ≤ b := hb ⟨_,⟨_,h',rfl⟩,rfl⟩
    rw [e.chart.right_inv ht] at h
    exact (show max a b < ‖v‖ from hv').not_ge (h.trans (le_max_right _ _))
  have hsplit (x : X) (hx : x ∉ e.compactSet) (hh' : x ∉ H) : x ∈ A ∪ B := by
    have hx' : x ∈ e.chart.source := by rwa [e.chart_source]
    have ht := e.chart.map_source hx'
    rw [e.chart_target] at ht
    by_cases h : ‖e.chart x‖ < a
    · exact Or.inl ⟨e.chart x,⟨ht,h⟩,e.chart.left_inv hx'⟩
    apply Or.inr
    refine ⟨e.chart x,?_,e.chart.left_inv hx'⟩
    exact lt_of_not_ge fun h' => hh' ⟨e.chart x,⟨le_of_not_gt h,h'⟩,e.chart.left_inv hx'⟩
  have h₁ : (Q ∩ (A ∪ B)).Nonempty := by
    by_contra h0
    have hcl : e.compactSet = interior Q ∩ Hᶜ := by
      ext x
      refine ⟨fun hx => ⟨hqi hx,fun h => hu h hx⟩,fun hx => ?_⟩
      by_contra h
      exact h0 ⟨x,interior_subset hx.1,hsplit x h hx.2⟩
    have ho : IsOpen e.compactSet := hcl.symm ▸ isOpen_interior.inter hh.isClosed.isOpen_compl
    have hall := IsClopen.eq_univ ⟨e.compactSet_isCompact.isClosed,ho⟩ hcore
    obtain ⟨x,hx⟩ := e.outerTail_nonempty e.radius
    have hs' := e.outerTail_subset_source le_rfl hx
    rw [e.chart_source,hall] at hs'
    exact hs' (mem_univ _)
  refine ⟨Q ∪ H,hQ.union hh,hq.trans subset_union_left,
    same_component hQ.isClosed hq subset_union_left ha0 hb0 hfa hfb h₁ ?_⟩
  exact fun x hx => hsplit x (fun h => hx (Or.inl (interior_subset (hqi h))))
    (fun h => hx (Or.inr h))

theorem atMostOneEnd_iff_compactSet_nonempty :
    AtMostOneEnd X ↔ e.compactSet.Nonempty :=
  ⟨e.compactSet_nonempty_of_atMostOneEnd,e.atMostOneEnd_of_compactSet_nonempty⟩

end JSPPenrose.AsymptoticEnd
