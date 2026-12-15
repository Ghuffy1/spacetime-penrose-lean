import JSPPenrose.AMOuterCore

/-! Equivalence of the purely topological one-end hypothesis with the nonempty-core
condition on a decaying asymptotically flat chart. The end is exhausted by the
connected coordinate tails. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.AsymptoticEnd

open Manifold Set Metric
open scoped Topology ContDiff Manifold

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] (e : AsymptoticEnd X)

theorem hasOneEnd_iff_compactSet_nonempty_of_noncompact [h : NoncompactSpace X] :
    HasOneEnd X ↔ e.compactSet.Nonempty :=
  ⟨e.compactSet_nonempty_of_hasOneEnd,
    fun hk => ⟨h.noncompact_univ,e.atMostOneEnd_of_compactSet_nonempty hk⟩⟩

theorem hasOneEnd_iff_compactSet_nonempty (d : SmoothInitialData X)
    (hd : e.HasRequiredDecay d) : HasOneEnd X ↔ e.compactSet.Nonempty := by
  let : NoncompactSpace X := ⟨fun hc => by
    obtain ⟨r,_,hr⟩ := e.exists_radius_avoiding_compact d hd hc
    obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ SpatialPoint r
    exact hr v hv (mem_univ _)⟩
  exact e.hasOneEnd_iff_compactSet_nonempty_of_noncompact

theorem hasOneEnd_iff_exhaustion (d : SmoothInitialData X) (hd : e.HasRequiredDecay d) :
    HasOneEnd X ↔ ∀ K : Set X, IsCompact K → ∃ r > e.radius,
      IsCompact (e.outerTail r)ᶜ ∧ K ⊆ (e.outerTail r)ᶜ ∧ IsConnected (e.outerTail r) := by
  constructor
  · intro ho K hK
    obtain ⟨r,_,hr⟩ := e.exists_radius_avoiding_compact d hd hK
    obtain ⟨s,hs⟩ := exists_gt (max e.radius r)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
    have hk := e.compactSet_nonempty_of_hasOneEnd ho
    refine ⟨s,h₁,e.isCompact_compl_outerTail d hd hk h₁.le,?_,
      e.outerTail_nonempty s,e.outerTail_isPreconnected h₁.le⟩
    rintro _ hx ⟨v,hv,rfl⟩
    exact hr v (h₂.trans hv) hx
  intro h
  constructor
  · intro hu
    obtain ⟨r,_,_,hK,hc⟩ := h univ hu
    obtain ⟨x,hx⟩ := hc.nonempty
    exact hK (mem_univ x) hx
  intro K hK
  obtain ⟨r,_,hr,hs,hc⟩ := h K hK
  refine ⟨(e.outerTail r)ᶜ,hr,hs,fun x hx y hy => ?_⟩
  have ht : e.outerTail r ⊆ Kᶜ := fun _ hp hk => hs hk hp
  exact hc.isPreconnected.subset_connectedComponentIn
    (by simpa only [mem_compl_iff,not_not] using hx) ht
    (by simpa only [mem_compl_iff,not_not] using hy)

end JSPPenrose.AsymptoticEnd
