module

public import JSPPenrose.ClosedSurface
public import JSPPenrose.EnclosingArea
public import Mathlib.Topology.Order.IsLUB

/-!
Enclosure by compact regions in the original manifold. The metric area
infimum ranges over compact smooth surfaces with these geometric enclosures.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure CompactEnclosure (surface : ClosedSurface M) (boundary : Set M) where
  region : Set M
  isCompact : IsCompact region
  boundary_subset : boundary ⊆ region
  surface_subset : surface.carrier ⊆ region
  frontier_subset : frontier region ⊆ surface.carrier

namespace CompactEnclosure

variable {surface : ClosedSurface M} {boundary : Set M}

theorem isClosed [T2Space M] (enclosure : CompactEnclosure surface boundary) :
    IsClosed enclosure.region := enclosure.isCompact.isClosed

theorem boundary_subset_interior_union (enclosure : CompactEnclosure surface boundary) :
    boundary ⊆ interior enclosure.region ∪ surface.carrier := by
  intro point hpoint
  by_cases hsurface : point ∈ surface.carrier
  · exact Or.inr hsurface
  · left
    apply (mem_interior_iff_notMem_frontier (enclosure.boundary_subset hpoint)).mpr
    exact fun hfrontier => hsurface (enclosure.frontier_subset hfrontier)

/-- Every connected set crossing the enclosing region meets the surface. -/
theorem connected_intersects [T2Space M] (enclosure : CompactEnclosure surface boundary)
    {connectedSet : Set M} (hconnected : IsPreconnected connectedSet)
    (hinside : (connectedSet ∩ enclosure.region).Nonempty)
    (houtside : (connectedSet \ enclosure.region).Nonempty) :
    (connectedSet ∩ surface.carrier).Nonempty := by
  by_contra hdisjoint
  have hnoSurface : ∀ point ∈ connectedSet, point ∉ surface.carrier := by
    intro point hpoint hsurface
    exact hdisjoint ⟨point, hpoint, hsurface⟩
  have hcover : connectedSet ⊆ interior enclosure.region ∪ enclosure.regionᶜ := by
    intro point hpoint
    by_cases hregion : point ∈ enclosure.region
    · left
      apply (mem_interior_iff_notMem_frontier hregion).mpr
      exact fun hfrontier => hnoSurface point hpoint (enclosure.frontier_subset hfrontier)
    · exact Or.inr hregion
  have hinsideInterior : (connectedSet ∩ interior enclosure.region).Nonempty := by
    obtain ⟨point, hpoint, hregion⟩ := hinside
    exact ⟨point, hpoint, (hcover hpoint).resolve_right (fun hnot => hnot hregion)⟩
  have hsubset : connectedSet ⊆ interior enclosure.region :=
    hconnected.subset_left_of_subset_union isOpen_interior enclosure.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover hinsideInterior
  obtain ⟨point, hpoint, hregion⟩ := houtside
  exact hregion (interior_subset (hsubset hpoint))

theorem continuous_image_intersects [T2Space M] (enclosure : CompactEnclosure surface boundary)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {path : X → M}
    (hpath : Continuous path) {start finish : X}
    (hstart : path start ∈ boundary) (hfinish : path finish ∉ enclosure.region) :
    ∃ point : X, path point ∈ surface.carrier := by
  obtain ⟨point, ⟨parameter, rfl⟩, hsurface⟩ := enclosure.connected_intersects
    (isPreconnected_range hpath)
    ⟨path start, mem_range_self start, enclosure.boundary_subset hstart⟩
    ⟨path finish, mem_range_self finish, hfinish⟩
  exact ⟨parameter, hsurface⟩

end CompactEnclosure

namespace ClosedSurface

def Encloses (surface : ClosedSurface M) (boundary : Set M) : Prop :=
  Nonempty (CompactEnclosure surface boundary)

theorem encloses_of_boundary_eq [T2Space M] (surface : ClosedSurface M) :
    surface.Encloses surface.carrier := by
  exact ⟨⟨surface.carrier, surface.isCompact, Subset.rfl, Subset.rfl,
    (surface.isClosed).frontier_subset⟩⟩

end ClosedSurface

namespace SmoothInitialData

variable [T2Space M]

def enclosingSurfaces (_data : SmoothInitialData M) : Set (ClosedSurface M) :=
  {surface | surface.Encloses ((𝓡∂ 3).boundary M)}

def geometricEnclosingAreas (data : SmoothInitialData M) : Set ℝ :=
  enclosingAreas data.enclosingSurfaces (fun surface => surface.realArea data)

def minimumEnclosingArea (data : SmoothInitialData M) : ℝ :=
  JSPPenrose.minimumEnclosingArea data.enclosingSurfaces (fun surface => surface.realArea data)

theorem geometricEnclosingAreas_bddBelow (data : SmoothInitialData M) :
    BddBelow data.geometricEnclosingAreas :=
  enclosingAreas_bddBelow (fun surface _ => surface.realArea_nonneg data)

theorem minimumEnclosingArea_nonneg (data : SmoothInitialData M)
    (hnonempty : data.enclosingSurfaces.Nonempty) : 0 ≤ data.minimumEnclosingArea :=
  JSPPenrose.minimumEnclosingArea_nonneg hnonempty
    (fun surface _ => surface.realArea_nonneg data)

theorem minimumEnclosingArea_le (data : SmoothInitialData M) (surface : ClosedSurface M)
    (hencloses : surface.Encloses ((𝓡∂ 3).boundary M)) :
    data.minimumEnclosingArea ≤ surface.realArea data :=
  minimumEnclosingArea_le_cut (fun other _ => other.realArea_nonneg data) hencloses

/-- The infimum admits a sequence of actual enclosing surfaces with decreasing areas. -/
theorem exists_areaMinimizingSequence (data : SmoothInitialData M)
    (hnonempty : data.enclosingSurfaces.Nonempty) :
    ∃ surfaces : ℕ → ClosedSurface M,
      (∀ n, surfaces n ∈ data.enclosingSurfaces) ∧
      Antitone (fun n => (surfaces n).realArea data) ∧
      Tendsto (fun n => (surfaces n).realArea data) atTop (𝓝 data.minimumEnclosingArea) := by
  have hareaNonempty : data.geometricEnclosingAreas.Nonempty := by
    exact hnonempty.image (fun surface : ClosedSurface M => surface.realArea data)
  obtain ⟨areas, hdecreasing, hlimit, hareas⟩ :=
    exists_seq_tendsto_sInf hareaNonempty data.geometricEnclosingAreas_bddBelow
  have hwitness : ∀ n, ∃ surface ∈ data.enclosingSurfaces, surface.realArea data = areas n := hareas
  choose surfaces hencloses hvalues using hwitness
  have hfunctions : (fun n => (surfaces n).realArea data) = areas := funext hvalues
  refine ⟨surfaces, hencloses, ?_, ?_⟩
  · rwa [hfunctions]
  · rw [hfunctions]
    exact hlimit

omit [T2Space M] in
theorem enclosingSurfaces_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.enclosingSurfaces = data.enclosingSurfaces := rfl

theorem minimumEnclosingArea_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.minimumEnclosingArea = data.minimumEnclosingArea := rfl

theorem minimumEnclosingArea_of_empty_boundary (data : SmoothInitialData M)
    (hboundary : (𝓡∂ 3).boundary M = ∅) : data.minimumEnclosingArea = 0 := by
  have hempty : (ClosedSurface.empty : ClosedSurface M) ∈ data.enclosingSurfaces := by
    change ClosedSurface.empty.Encloses ((𝓡∂ 3).boundary M)
    rw [hboundary, ← ClosedSurface.empty_carrier]
    exact ClosedSurface.empty.encloses_of_boundary_eq
  apply le_antisymm
  · simpa only [ClosedSurface.empty_realArea] using data.minimumEnclosingArea_le ClosedSurface.empty hempty
  · exact data.minimumEnclosingArea_nonneg ⟨ClosedSurface.empty, hempty⟩

end SmoothInitialData

end

end JSPPenrose
