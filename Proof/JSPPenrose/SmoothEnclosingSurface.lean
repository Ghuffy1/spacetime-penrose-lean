module

public import JSPPenrose.SmoothClosedSurface
public import JSPPenrose.BoundaryManifold

/-!
Enclosure and the minimum-area functional for smooth compact embedded
surfaces, including surfaces with tangential contact at the original boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothClosedSurface

def Encloses (surface : SmoothClosedSurface M) (boundary : Set M) : Prop :=
  ∃ region : Set M, IsCompact region ∧ boundary ⊆ region ∧ surface.carrier ⊆ region ∧
    frontier region ⊆ surface.carrier

theorem encloses_self [T2Space M] (surface : SmoothClosedSurface M) :
    surface.Encloses surface.carrier :=
  ⟨surface.carrier, surface.isCompact, Subset.rfl, Subset.rfl, surface.isClosed.frontier_subset⟩

theorem isInterior_of_disjoint_boundary (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) (point : surface.carrier) :
    (𝓡∂ 3).IsInteriorPoint (point : M) := by
  apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point.val).mpr
  exact fun hboundary => Set.disjoint_left.mp hdisjoint hboundary point.property

theorem image_encloses [T2Space M] (surface : SmoothClosedSurface M)
    (hencloses : surface.Encloses ((𝓡∂ 3).boundary M)) (map : M → M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : IsClosedEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hinward : ∀ point, (𝓡∂ 3).IsInteriorPoint (map point))
    (hopen : ∀ region : Set M, IsOpen region →
      (∀ point ∈ region, (𝓡∂ 3).IsInteriorPoint point) → IsOpen (map '' region))
    {motionSet : Set M} (hcompact : IsCompact motionSet)
    (hfixed : ∀ point ∉ motionSet, map point = point) :
    (surface.image map hsmooth hembedding.isEmbedding hderivative).Encloses
      ((𝓡∂ 3).boundary M) := by
  obtain ⟨region, hregion, hboundary, hsurface, hfrontier⟩ := hencloses
  let transported := (map '' regionᶜ)ᶜ
  have hclosed : IsClosed transported := by
    apply (hopen regionᶜ hregion.isClosed.isOpen_compl ?_).isClosed_compl
    intro point hpoint
    apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mpr
    exact fun hpointBoundary => hpoint (hboundary hpointBoundary)
  refine ⟨transported, ?_, ?_, ?_, ?_⟩
  · apply (hcompact.union hregion).of_isClosed_subset hclosed
    intro point hpoint
    by_cases hmotion : point ∈ motionSet
    · exact Or.inl hmotion
    · right
      by_contra houtside
      exact hpoint ⟨point, houtside, hfixed point hmotion⟩
  · intro point hpointBoundary hpoint
    obtain ⟨original, _, hequal⟩ := hpoint
    have hinterior := hinward original
    rw [hequal] at hinterior
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp hinterior hpointBoundary
  · rintro _ ⟨point, hpoint, rfl⟩ ⟨other, houtside, hequal⟩
    have hsame := hembedding.injective hequal
    subst other
    exact houtside (hsurface hpoint)
  · intro point hpoint
    have htransported : point ∈ transported := hclosed.frontier_subset hpoint
    have hclosure : point ∈ closure (map '' regionᶜ) := by
      apply frontier_subset_closure
      simpa only [transported, frontier_compl] using hpoint
    rw [hembedding.closure_image_eq] at hclosure
    obtain ⟨original, horiginal, rfl⟩ := hclosure
    have hinside : original ∈ region := by
      by_contra houtside
      exact htransported ⟨original, houtside, rfl⟩
    have hnotInterior : original ∉ interior region := by
      simpa only [closure_compl, mem_compl_iff] using horiginal
    exact ⟨original, hfrontier ((mem_frontier_iff_notMem_interior hinside).mpr hnotInterior), rfl⟩

theorem image_disjoint_boundary (surface : SmoothClosedSurface M) (map : M → M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hinward : ∀ point, (𝓡∂ 3).IsInteriorPoint (map point)) :
    Disjoint ((𝓡∂ 3).boundary M) (surface.image map hsmooth hembedding hderivative).carrier := by
  apply Set.disjoint_left.mpr
  rintro _ hboundary ⟨original, _, rfl⟩
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (map original)).mp
    (hinward original) hboundary

end SmoothClosedSurface

namespace ClosedSurface

theorem toSmoothClosedSurface_encloses (surface : ClosedSurface M) {boundary : Set M}
    (hencloses : surface.Encloses boundary) : surface.toSmoothClosedSurface.Encloses boundary := by
  obtain ⟨enclosure⟩ := hencloses
  exact ⟨enclosure.region, enclosure.isCompact, enclosure.boundary_subset,
    enclosure.surface_subset, enclosure.frontier_subset⟩

end ClosedSurface

namespace SmoothInitialData

variable [T2Space M]

def smoothEnclosingSurfaces (_data : SmoothInitialData M) : Set (SmoothClosedSurface M) :=
  {surface | surface.Encloses ((𝓡∂ 3).boundary M)}

def minimumSmoothEnclosingArea (data : SmoothInitialData M) : ℝ :=
  JSPPenrose.minimumEnclosingArea data.smoothEnclosingSurfaces (fun surface => surface.realArea data)

def interiorSmoothEnclosingSurfaces (data : SmoothInitialData M) : Set (SmoothClosedSurface M) :=
  {surface | surface ∈ data.smoothEnclosingSurfaces ∧ Disjoint ((𝓡∂ 3).boundary M) surface.carrier}

def minimumInteriorSmoothEnclosingArea (data : SmoothInitialData M) : ℝ :=
  JSPPenrose.minimumEnclosingArea data.interiorSmoothEnclosingSurfaces
    (fun surface => surface.realArea data)

theorem smoothEnclosingSurfaces_nonempty (data : SmoothInitialData M) :
    data.smoothEnclosingSurfaces.Nonempty :=
  ⟨data.boundarySurface.toSmoothClosedSurface,
    data.boundarySurface.toSmoothClosedSurface_encloses data.boundarySurface_encloses⟩

theorem minimumSmoothEnclosingArea_nonneg (data : SmoothInitialData M) :
    0 ≤ data.minimumSmoothEnclosingArea :=
  JSPPenrose.minimumEnclosingArea_nonneg data.smoothEnclosingSurfaces_nonempty
    (fun surface _ => surface.realArea_nonneg data)

theorem minimumSmoothEnclosingArea_le (data : SmoothInitialData M)
    (surface : SmoothClosedSurface M) (hsurface : surface ∈ data.smoothEnclosingSurfaces) :
    data.minimumSmoothEnclosingArea ≤ surface.realArea data :=
  JSPPenrose.minimumEnclosingArea_le_cut (fun surface _ => surface.realArea_nonneg data) hsurface

theorem minimumSmoothEnclosingArea_le_previous (data : SmoothInitialData M) :
    data.minimumSmoothEnclosingArea ≤ data.minimumEnclosingArea := by
  have hcomparison := minimumEnclosingArea_comparison
    (original := data.smoothEnclosingSurfaces) (modified := data.enclosingSurfaces)
    (originalArea := fun surface => surface.realArea data)
    (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ)) (by norm_num)
    (fun surface _ => surface.realArea_nonneg data) data.enclosingSurfaces_nonempty
    (fun surface hsurface => ⟨surface.toSmoothClosedSurface,
      surface.toSmoothClosedSurface_encloses hsurface, by
        rw [surface.toSmoothClosedSurface_realArea, one_mul]⟩)
  simpa only [minimumSmoothEnclosingArea, SmoothInitialData.minimumEnclosingArea, one_mul]
    using hcomparison

end SmoothInitialData

end

end JSPPenrose
