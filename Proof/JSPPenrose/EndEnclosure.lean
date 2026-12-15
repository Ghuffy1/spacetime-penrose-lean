module

public import JSPPenrose.NestedOutwardNormals
public import JSPPenrose.SurfaceEndDirection

/-!
Regular compact enclosures with a connected exterior containing the selected
asymptotic end. Interior enclosing surfaces reduce to this class without an
increase in area. For regular input enclosures, the reduction also preserves
the outward normals and componentwise trapped conditions on retained components.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure EndEnclosure (surface : ClosedSurface M) (boundary : Set M)
    (endChart : AsymptoticEnd M) extends CompactEnclosure surface boundary where
  regular : closure (interior region) = region
  frontier_eq : frontier region = surface.carrier
  isInterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)
  exterior_connected : IsConnected regionᶜ
  tail_outside : ∃ radius > endChart.radius, endChart.outerTail radius ⊆ regionᶜ

namespace CompactEnclosure

variable {surface : ClosedSurface M} {boundary : Set M}

def outwardNormal (enclosure : CompactEnclosure surface boundary) (data : SmoothInitialData M)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    surface.embedded.UnitNormalField data :=
  surface.embedded.outwardUnitNormal data enclosure.region hregular
    (by simpa only [surface.range_embedded] using hfrontier) hinterior

end CompactEnclosure

namespace EndEnclosure

variable {surface : ClosedSurface M} {boundary : Set M} {endChart : AsymptoticEnd M}

def outwardNormal (enclosure : EndEnclosure surface boundary endChart) (data : SmoothInitialData M) :
    surface.embedded.UnitNormalField data :=
  enclosure.toCompactEnclosure.outwardNormal data enclosure.regular enclosure.frontier_eq
    enclosure.isInterior

theorem surface_encloses (enclosure : EndEnclosure surface boundary endChart) :
    surface.Encloses boundary := ⟨enclosure.toCompactEnclosure⟩

theorem outwardNormal_joins_end (enclosure : EndEnclosure surface boundary endChart)
    (data : SmoothInitialData M) :
    ∃ radius > endChart.radius, ∀ coordinate : SpatialPoint, radius < ‖coordinate‖ →
      ∀ point : surface.carrier, ∀ᶠ parameter in 𝓝[>] (0 : ℝ),
        JoinedIn enclosure.regionᶜ
          (chartRay point.val ((enclosure.outwardNormal data).value point) parameter)
          (endChart.chart.symm coordinate) := by
  obtain ⟨radius, hradius, htail⟩ := enclosure.tail_outside
  refine ⟨radius, hradius, fun coordinate hcoordinate point => ?_⟩
  exact surface.embedded.outwardUnitNormal_joins_complement_point data enclosure.region
    enclosure.regular (by simpa only [surface.range_embedded] using enclosure.frontier_eq)
    enclosure.isInterior enclosure.exterior_connected point (endChart.chart.symm coordinate)
    (htail ⟨coordinate, hcoordinate, rfl⟩)

theorem region_eq [T2Space M] (first second : EndEnclosure surface boundary endChart) :
    first.region = second.region := by
  obtain ⟨firstRadius, _, hfirstTail⟩ := first.tail_outside
  obtain ⟨secondRadius, _, hsecondTail⟩ := second.tail_outside
  obtain ⟨coordinate, hcoordinate⟩ :=
    NormedSpace.exists_lt_norm ℝ SpatialPoint (max firstRadius secondRadius)
  let basePoint := endChart.chart.symm coordinate
  have hfirstPoint : basePoint ∈ first.regionᶜ :=
    hfirstTail ⟨coordinate, lt_of_le_of_lt (le_max_left _ _) hcoordinate, rfl⟩
  have hsecondPoint : basePoint ∈ second.regionᶜ :=
    hsecondTail ⟨coordinate, lt_of_le_of_lt (le_max_right _ _) hcoordinate, rfl⟩
  have hfirstComponent : first.regionᶜ = connectedComponentIn surface.carrierᶜ basePoint := by
    apply Subset.antisymm
    · apply first.exterior_connected.isPreconnected.subset_connectedComponentIn hfirstPoint
      exact fun point hpoint hsurface => hpoint (first.surface_subset hsurface)
    · exact first.toCompactEnclosure.complementComponent_subset_compl hfirstPoint
  have hsecondComponent : second.regionᶜ = connectedComponentIn surface.carrierᶜ basePoint := by
    apply Subset.antisymm
    · apply second.exterior_connected.isPreconnected.subset_connectedComponentIn hsecondPoint
      exact fun point hpoint hsurface => hpoint (second.surface_subset hsurface)
    · exact second.toCompactEnclosure.complementComponent_subset_compl hsecondPoint
  apply Set.Subset.antisymm
  · intro point hpoint
    by_contra hsecond
    have hcomponent := hsecondComponent.subset hsecond
    exact hfirstComponent.symm.subset hcomponent hpoint
  · intro point hpoint
    by_contra hfirst
    have hcomponent := hfirstComponent.subset hfirst
    exact hsecondComponent.symm.subset hcomponent hpoint

theorem outwardNormal_eq [T2Space M] (first second : EndEnclosure surface boundary endChart)
    (data : SmoothInitialData M) : first.outwardNormal data = second.outwardNormal data := by
  apply EmbeddedSurface.UnitNormalField.ext_value
  intro point
  exact surface.outwardNormal_restrict_value_of_region_subset surface data first.regular
    (by simpa only [surface.range_embedded] using first.frontier_eq) first.isInterior second.regular
    (by simpa only [surface.range_embedded] using second.frontier_eq) second.isInterior
    (first.region_eq second).subset Subset.rfl point

theorem carrier_nonempty_of_region_nonempty [ConnectedSpace M]
    (enclosure : EndEnclosure surface boundary endChart) (hregion : enclosure.region.Nonempty) :
    surface.carrier.Nonempty := by
  have hproper : enclosure.region ≠ univ := by
    intro hequal
    obtain ⟨radius, _, htail⟩ := enclosure.tail_outside
    obtain ⟨coordinate, hcoordinate⟩ := NormedSpace.exists_lt_norm ℝ SpatialPoint radius
    have houtside := htail ⟨coordinate, hcoordinate, rfl⟩
    rw [hequal] at houtside
    exact houtside (mem_univ _)
  have hfrontier := nonempty_frontier_iff.mpr ⟨hregion, hproper⟩
  rwa [enclosure.frontier_eq] at hfrontier

end EndEnclosure

namespace CompactEnclosure

variable [T2Space M] [ConnectedSpace M] {surface : ClosedSurface M} {boundary : Set M}

theorem exists_endEnclosure (enclosure : CompactEnclosure surface boundary)
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) :
    ∃ (active : ClosedSurface M) (endEnclosure : EndEnclosure active boundary endChart),
      active.carrier ⊆ surface.carrier ∧ active.realArea data ≤ surface.realArea data ∧
      closure (interior enclosure.region) ⊆ endEnclosure.region := by
  obtain ⟨filled, henlarged, hconnected, radius, _, htail⟩ :=
    enclosure.exists_filled_enclosure endChart data hdecay hcore
  let active := filled.activeSurface hinterior
  let compact := filled.activeEnclosure hinterior hdisjoint
  let cutoff := max radius endChart.radius + 1
  have hcutoff : endChart.radius < cutoff := by
    dsimp [cutoff]
    linarith [le_max_right radius endChart.radius]
  let result : EndEnclosure active boundary endChart := {
    toCompactEnclosure := compact
    regular := filled.closure_interior_regularRegion
    frontier_eq := rfl
    isInterior := filled.activeSurface_isInterior hinterior
    exterior_connected := filled.regularComplement_isConnected hconnected
    tail_outside := by
      refine ⟨cutoff, hcutoff, ?_⟩
      rintro _ ⟨coordinate, hcoordinate, rfl⟩
      apply compl_subset_compl.mpr filled.regularRegion_subset
      apply htail
      refine ⟨coordinate, ?_, rfl⟩
      have : radius ≤ cutoff := by
        dsimp [cutoff]
        linarith [le_max_left radius endChart.radius]
      exact lt_of_le_of_lt this hcoordinate
  }
  refine ⟨active, result, filled.activeSurface_subset hinterior,
    filled.activeSurface_realArea_le data hinterior, ?_⟩
  exact closure_mono (interior_mono henlarged)

theorem exists_endEnclosure_preserving_normal (enclosure : CompactEnclosure surface boundary)
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) :
    ∃ (active : ClosedSurface M) (endEnclosure : EndEnclosure active boundary endChart)
      (hsubset : active.carrier ⊆ surface.carrier),
      active.realArea data ≤ surface.realArea data ∧ enclosure.region ⊆ endEnclosure.region ∧
      surface.restrictNormal active data hsubset
        (enclosure.outwardNormal data hregular hfrontier hinterior) =
          endEnclosure.outwardNormal data := by
  obtain ⟨active, endEnclosure, hsubset, harea, hclosure⟩ :=
    enclosure.exists_endEnclosure endChart data hdecay hcore hinterior hdisjoint
  have hregion : enclosure.region ⊆ endEnclosure.region := by
    rwa [hregular] at hclosure
  refine ⟨active, endEnclosure, hsubset, harea, hregion, ?_⟩
  exact surface.outwardNormal_restrict_of_region_subset active data hregular
    (by simpa only [surface.range_embedded] using hfrontier) hinterior endEnclosure.regular
    (by simpa only [active.range_embedded] using endEnclosure.frontier_eq)
    endEnclosure.isInterior hregion hsubset

theorem exists_weaklyTrapped_endEnclosure (enclosure : CompactEnclosure surface boundary)
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier)
    (htrapped : surface.IsComponentwiseWeaklyTrapped data
      (enclosure.outwardNormal data hregular hfrontier hinterior)) :
    ∃ (active : ClosedSurface M) (endEnclosure : EndEnclosure active boundary endChart),
      active.carrier ⊆ surface.carrier ∧ active.realArea data ≤ surface.realArea data ∧
      active.IsComponentwiseWeaklyTrapped data (endEnclosure.outwardNormal data) := by
  obtain ⟨active, endEnclosure, hsubset, harea, _, hnormal⟩ :=
    enclosure.exists_endEnclosure_preserving_normal endChart data hdecay hcore hregular hfrontier
      hinterior hdisjoint
  refine ⟨active, endEnclosure, hsubset, harea, ?_⟩
  have hrestricted := surface.isComponentwiseWeaklyTrapped_restrictNormal active data hsubset
    (enclosure.outwardNormal data hregular hfrontier hinterior) htrapped
  rwa [hnormal] at hrestricted

theorem exists_nonempty_weaklyTrapped_endEnclosure (enclosure : CompactEnclosure surface boundary)
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) (hnonempty : surface.carrier.Nonempty)
    (htrapped : surface.IsComponentwiseWeaklyTrapped data
      (enclosure.outwardNormal data hregular hfrontier hinterior)) :
    ∃ (active : ClosedSurface M) (endEnclosure : EndEnclosure active boundary endChart),
      active.carrier.Nonempty ∧ active.carrier ⊆ surface.carrier ∧
      active.realArea data ≤ surface.realArea data ∧
      active.IsComponentwiseWeaklyTrapped data (endEnclosure.outwardNormal data) := by
  obtain ⟨active, endEnclosure, hsubset, harea, hregion, hnormal⟩ :=
    enclosure.exists_endEnclosure_preserving_normal endChart data hdecay hcore hregular hfrontier
      hinterior hdisjoint
  have hactive := endEnclosure.carrier_nonempty_of_region_nonempty
    (hnonempty.mono (enclosure.surface_subset.trans hregion))
  refine ⟨active, endEnclosure, hactive, hsubset, harea, ?_⟩
  have hrestricted := surface.isComponentwiseWeaklyTrapped_restrictNormal active data hsubset
    (enclosure.outwardNormal data hregular hfrontier hinterior) htrapped
  rwa [hnormal] at hrestricted

theorem exists_marginal_endEnclosure (enclosure : CompactEnclosure surface boundary)
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier)
    (hmarginal : surface.IsComponentwiseMarginal data
      (enclosure.outwardNormal data hregular hfrontier hinterior)) :
    ∃ (active : ClosedSurface M) (endEnclosure : EndEnclosure active boundary endChart),
      active.carrier ⊆ surface.carrier ∧ active.realArea data ≤ surface.realArea data ∧
      active.IsComponentwiseMarginal data (endEnclosure.outwardNormal data) := by
  obtain ⟨active, endEnclosure, hsubset, harea, _, hnormal⟩ :=
    enclosure.exists_endEnclosure_preserving_normal endChart data hdecay hcore hregular hfrontier
      hinterior hdisjoint
  refine ⟨active, endEnclosure, hsubset, harea, ?_⟩
  have hrestricted := surface.isComponentwiseMarginal_restrictNormal active data hsubset
    (enclosure.outwardNormal data hregular hfrontier hinterior) hmarginal
  rwa [hnormal] at hrestricted

end CompactEnclosure

end

end JSPPenrose
