module

public import JSPPenrose.SurfaceRestriction
public import JSPPenrose.SurfaceOutwardNormal

/-!
Regularizing an enclosure and retaining its active surface produces a
compact enclosure with exact frontier and a smooth outward unit normal.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactEnclosure

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {surface : ClosedSurface M} {boundary : Set M}

def activeSurface (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) : ClosedSurface M :=
  surface.activeFrontier enclosure.regularRegion enclosure.closure_interior_regularRegion
    enclosure.frontier_regularRegion_subset hinterior

theorem activeSurface_carrier (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (enclosure.activeSurface hinterior).carrier = frontier enclosure.regularRegion := rfl

theorem activeSurface_subset (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (enclosure.activeSurface hinterior).carrier ⊆ surface.carrier :=
  enclosure.frontier_regularRegion_subset

def activeEnclosure (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) :
    CompactEnclosure (enclosure.activeSurface hinterior) boundary where
  region := enclosure.regularRegion
  isCompact := enclosure.isCompact_regularRegion
  boundary_subset := enclosure.boundary_subset_regularRegion hdisjoint
  surface_subset := enclosure.isClosed_regularRegion.frontier_subset
  frontier_subset := Subset.rfl

theorem activeEnclosure_region (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) :
    (enclosure.activeEnclosure hinterior hdisjoint).region = enclosure.regularRegion := rfl

theorem activeSurface_encloses (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hdisjoint : Disjoint boundary surface.carrier) :
    (enclosure.activeSurface hinterior).Encloses boundary :=
  ⟨enclosure.activeEnclosure hinterior hdisjoint⟩

theorem activeSurface_realArea_le (enclosure : CompactEnclosure surface boundary)
    (data : SmoothInitialData M)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (enclosure.activeSurface hinterior).realArea data ≤ surface.realArea data :=
  (enclosure.activeSurface hinterior).realArea_mono surface data (enclosure.activeSurface_subset hinterior)

theorem activeSurface_isInterior (enclosure : CompactEnclosure surface boundary)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (point : (enclosure.activeSurface hinterior).carrier) :
    (𝓡∂ 3).IsInteriorPoint (point : M) :=
  hinterior ⟨point.val, enclosure.activeSurface_subset hinterior point.property⟩

def activeOutwardUnitNormal (enclosure : CompactEnclosure surface boundary)
    (data : SmoothInitialData M)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (enclosure.activeSurface hinterior).embedded.UnitNormalField data :=
  (enclosure.activeSurface hinterior).embedded.outwardUnitNormal data enclosure.regularRegion
    enclosure.closure_interior_regularRegion
    (by rw [ClosedSurface.range_embedded]; rfl) (enclosure.activeSurface_isInterior hinterior)

end

end JSPPenrose.CompactEnclosure
