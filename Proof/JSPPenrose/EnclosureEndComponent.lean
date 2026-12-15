module

public import JSPPenrose.EndCompactification
public import JSPPenrose.EnclosureFrontier

/-!
Fill complementary cavities by taking the complement of the component
containing a distant coordinate tail. The resulting region is compact and
its complement is connected. Regularization preserves that connectivity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactEnclosure

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  {surface : ClosedSurface M} {boundary : Set M}

theorem regularComplement_isConnected (enclosure : CompactEnclosure surface boundary)
    (hconnected : IsConnected enclosure.regionᶜ) :
    IsConnected enclosure.regularRegionᶜ := by
  apply hconnected.subset_closure (compl_subset_compl.mpr enclosure.regularRegion_subset)
  intro point hpoint
  by_contra houtside
  have hinterior : point ∈ interior enclosure.region := by
    have : point ∈ (closure enclosure.regionᶜ)ᶜ := houtside
    simpa only [closure_compl, compl_compl] using this
  exact hpoint (subset_closure hinterior)

theorem exists_filled_enclosure [ConnectedSpace M]
    (enclosure : CompactEnclosure surface boundary) (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) :
    ∃ filled : CompactEnclosure surface boundary,
      enclosure.region ⊆ filled.region ∧ IsConnected filled.regionᶜ ∧
      ∃ radius > (0 : ℝ), endChart.outerTail radius ⊆ filled.regionᶜ := by
  obtain ⟨bound, _, havoids⟩ :=
    endChart.exists_radius_avoiding_compact data hdecay enclosure.isCompact
  let radius := max bound endChart.radius
  have hradius : endChart.radius ≤ radius := le_max_right _ _
  have htailOutside : endChart.outerTail radius ⊆ enclosure.regionᶜ := by
    rintro _ ⟨coordinate, hcoordinate, rfl⟩
    exact havoids coordinate (lt_of_le_of_lt (le_max_left _ _) hcoordinate)
  have htailSurface : endChart.outerTail radius ⊆ surface.carrierᶜ := by
    intro point hpoint hsurface
    exact htailOutside hpoint (enclosure.surface_subset hsurface)
  obtain ⟨basePoint, hbasePoint⟩ := endChart.outerTail_nonempty radius
  let component := connectedComponentIn surface.carrierᶜ basePoint
  have htailComponent : endChart.outerTail radius ⊆ component :=
    (endChart.outerTail_isPreconnected hradius).subset_connectedComponentIn hbasePoint htailSurface
  have hcomponentOpen : IsOpen component := surface.isOpen_complementComponent basePoint
  have hcomponentConnected : IsConnected component :=
    isConnected_connectedComponentIn_iff.mpr (htailSurface hbasePoint)
  have hcomponentCompactComplement : IsCompact componentᶜ :=
    (endChart.isCompact_compl_outerTail data hdecay hcore hradius).of_isClosed_subset
      hcomponentOpen.isClosed_compl (compl_subset_compl.mpr htailComponent)
  have hcomponentOutside : component ⊆ enclosure.regionᶜ :=
    enclosure.complementComponent_subset_compl (htailOutside hbasePoint)
  have hregionSubset : enclosure.region ⊆ componentᶜ := by
    intro point hpoint hcomponent
    exact hcomponentOutside hcomponent hpoint
  let filled : CompactEnclosure surface boundary := {
    region := componentᶜ
    isCompact := hcomponentCompactComplement
    boundary_subset := enclosure.boundary_subset.trans hregionSubset
    surface_subset := by
      intro point hpoint hcomponent
      exact connectedComponentIn_subset surface.carrierᶜ basePoint hcomponent hpoint
    frontier_subset := by
      simpa only [frontier_compl] using surface.frontier_complementComponent_subset basePoint
  }
  refine ⟨filled, hregionSubset, ?_, radius,
    lt_of_lt_of_le endChart.radius_pos hradius, ?_⟩
  · simpa only [filled, compl_compl] using hcomponentConnected
  · simpa only [filled, compl_compl] using htailComponent

theorem exists_active_end_enclosure [ConnectedSpace M]
    (enclosure : CompactEnclosure surface boundary) (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) :
    ∃ (active : ClosedSurface M) (filled : CompactEnclosure active boundary),
      active.carrier ⊆ surface.carrier ∧ active.realArea data ≤ surface.realArea data ∧
      filled.region = closure (interior filled.region) ∧
      frontier filled.region = active.carrier ∧ IsConnected filled.regionᶜ ∧
      ∃ radius > (0 : ℝ), endChart.outerTail radius ⊆ filled.regionᶜ := by
  obtain ⟨filled, _, hconnected, radius, hradius, htail⟩ :=
    enclosure.exists_filled_enclosure endChart data hdecay hcore
  refine ⟨filled.activeSurface hinterior, filled.activeEnclosure hinterior hdisjoint,
    filled.activeSurface_subset hinterior, filled.activeSurface_realArea_le data hinterior,
    ?_, ?_, ?_, radius, hradius, ?_⟩
  · exact filled.closure_interior_regularRegion.symm
  · rfl
  · exact filled.regularComplement_isConnected hconnected
  · exact htail.trans (compl_subset_compl.mpr filled.regularRegion_subset)

end

end JSPPenrose.CompactEnclosure
