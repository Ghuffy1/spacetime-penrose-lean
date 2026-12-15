module

public import JSPPenrose.EnclosingSurface
public import Mathlib.Topology.Connected.LocallyConnected

/-!
Complement components and regularized enclosed regions. The region can
be replaced by the closure of its interior while preserving the original
boundary whenever the enclosing surface is disjoint from that boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactEnclosure

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {surface : ClosedSurface M} {boundary : Set M}

def regularRegion (enclosure : CompactEnclosure surface boundary) : Set M :=
  closure (interior enclosure.region)

theorem isClosed_regularRegion (enclosure : CompactEnclosure surface boundary) :
    IsClosed enclosure.regularRegion := isClosed_closure

theorem regularRegion_subset [T2Space M] (enclosure : CompactEnclosure surface boundary) :
    enclosure.regularRegion ⊆ enclosure.region :=
  enclosure.isClosed.closure_subset_iff.mpr interior_subset

theorem isCompact_regularRegion [T2Space M] (enclosure : CompactEnclosure surface boundary) :
    IsCompact enclosure.regularRegion :=
  enclosure.isCompact.of_isClosed_subset enclosure.isClosed_regularRegion enclosure.regularRegion_subset

theorem interior_regularRegion [T2Space M] (enclosure : CompactEnclosure surface boundary) :
    interior enclosure.regularRegion = interior enclosure.region := by
  apply Subset.antisymm (interior_mono enclosure.regularRegion_subset)
  exact interior_maximal subset_closure isOpen_interior

theorem closure_interior_regularRegion [T2Space M]
    (enclosure : CompactEnclosure surface boundary) :
    closure (interior enclosure.regularRegion) = enclosure.regularRegion := by
  rw [enclosure.interior_regularRegion]
  rfl

theorem frontier_regularRegion_subset (enclosure : CompactEnclosure surface boundary) :
    frontier enclosure.regularRegion ⊆ surface.carrier :=
  frontier_closure_subset.trans (frontier_interior_subset.trans enclosure.frontier_subset)

theorem boundary_subset_regularRegion (enclosure : CompactEnclosure surface boundary)
    (hdisjoint : Disjoint boundary surface.carrier) : boundary ⊆ enclosure.regularRegion := by
  intro point hpoint
  apply subset_closure
  exact (enclosure.boundary_subset_interior_union hpoint).resolve_right
    (Set.disjoint_left.mp hdisjoint hpoint)

theorem removed_region_subset_surface [T2Space M] (enclosure : CompactEnclosure surface boundary) :
    enclosure.region \ enclosure.regularRegion ⊆ surface.carrier := by
  intro point hpoint
  apply enclosure.frontier_subset
  rw [enclosure.isClosed.frontier_eq]
  exact ⟨hpoint.1, fun hinterior => hpoint.2 (subset_closure hinterior)⟩

theorem preconnected_subset_or_subset_compl [T2Space M]
    (enclosure : CompactEnclosure surface boundary) {connectedSet : Set M}
    (hconnected : IsPreconnected connectedSet) (hdisjoint : Disjoint connectedSet surface.carrier) :
    connectedSet ⊆ enclosure.region ∨ connectedSet ⊆ enclosure.regionᶜ := by
  by_cases hinside : (connectedSet ∩ enclosure.region).Nonempty
  · left
    intro point hpoint
    by_contra houtside
    obtain ⟨other, hother, hsurface⟩ :=
      enclosure.connected_intersects hconnected hinside ⟨point, hpoint, houtside⟩
    exact Set.disjoint_left.mp hdisjoint hother hsurface
  · right
    intro point hpoint hregion
    exact hinside ⟨point, hpoint, hregion⟩

theorem complementComponent_subset_region [T2Space M]
    (enclosure : CompactEnclosure surface boundary) {point : M}
    (hpoint : point ∈ enclosure.region) (hoffsurface : point ∉ surface.carrier) :
    connectedComponentIn surface.carrierᶜ point ⊆ enclosure.region := by
  have hdisjoint : Disjoint (connectedComponentIn surface.carrierᶜ point) surface.carrier :=
    disjoint_compl_left.mono_left (connectedComponentIn_subset _ _)
  rcases enclosure.preconnected_subset_or_subset_compl isPreconnected_connectedComponentIn hdisjoint
    with hinside | houtside
  · exact hinside
  · exact False.elim (houtside (mem_connectedComponentIn hoffsurface) hpoint)

theorem complementComponent_subset_compl [T2Space M]
    (enclosure : CompactEnclosure surface boundary) {point : M}
    (hpoint : point ∉ enclosure.region) :
    connectedComponentIn surface.carrierᶜ point ⊆ enclosure.regionᶜ := by
  have hoffsurface : point ∉ surface.carrier := fun hsurface => hpoint (enclosure.surface_subset hsurface)
  have hdisjoint : Disjoint (connectedComponentIn surface.carrierᶜ point) surface.carrier :=
    disjoint_compl_left.mono_left (connectedComponentIn_subset _ _)
  rcases enclosure.preconnected_subset_or_subset_compl isPreconnected_connectedComponentIn hdisjoint
    with hinside | houtside
  · exact False.elim (hpoint (hinside (mem_connectedComponentIn hoffsurface)))
  · exact houtside

end

end JSPPenrose.CompactEnclosure

namespace JSPPenrose.ClosedSurface

noncomputable section

open Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem isOpen_complementComponent (surface : ClosedSurface M) (point : M) :
    IsOpen (connectedComponentIn surface.carrierᶜ point) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  exact surface.isClosed.isOpen_compl.connectedComponentIn

theorem frontier_complementComponent_subset (surface : ClosedSurface M) (point : M) :
    frontier (connectedComponentIn surface.carrierᶜ point) ⊆ surface.carrier := by
  intro other hfrontier
  by_contra hoffsurface
  have hother : other ∈ connectedComponentIn surface.carrierᶜ other :=
    mem_connectedComponentIn hoffsurface
  have hclosure : other ∈ closure (connectedComponentIn surface.carrierᶜ point) :=
    frontier_subset_closure hfrontier
  obtain ⟨nearby, hnearbyOther, hnearbyPoint⟩ :=
    mem_closure_iff_nhds.mp hclosure (connectedComponentIn surface.carrierᶜ other)
      ((surface.isOpen_complementComponent other).mem_nhds hother)
  have hequal : connectedComponentIn surface.carrierᶜ point =
      connectedComponentIn surface.carrierᶜ other :=
    (connectedComponentIn_eq hnearbyPoint).trans (connectedComponentIn_eq hnearbyOther).symm
  rw [(surface.isOpen_complementComponent point).frontier_eq] at hfrontier
  apply hfrontier.2
  rwa [hequal]

theorem area_mono (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : first.carrier ⊆ second.carrier) : first.area data ≤ second.area data := by
  rw [first.area_eq, second.area_eq]
  exact measure_mono hsubset

theorem realArea_mono (first second : ClosedSurface M) (data : SmoothInitialData M)
    (hsubset : first.carrier ⊆ second.carrier) : first.realArea data ≤ second.realArea data := by
  change (first.area data).toReal ≤ (second.area data).toReal
  exact ENNReal.toReal_mono (ne_of_lt (second.area_lt_top data)) (first.area_mono second data hsubset)

end

end JSPPenrose.ClosedSurface
