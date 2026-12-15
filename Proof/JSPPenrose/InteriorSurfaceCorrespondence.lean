module

public import JSPPenrose.InteriorSmoothEmbedding
public import JSPPenrose.BoundaryAreaApproximation
public import JSPPenrose.EndEnclosingArea

/-!
Interior smooth surfaces have the chart-normal-form representation used by
the enclosure theory. Their carriers, enclosing regions and metric areas agree.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothClosedSurface

def toClosedSurface (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) : ClosedSurface M where
  carrier := surface.carrier
  chartedSpace := surface.chartedSpace
  isManifold := surface.isManifold
  smoothEmbedding := isSmoothEmbedding_of_interior
    (Subtype.val : surface.carrier → M) surface.inclusion_smooth surface.inclusion_isEmbedding
    surface.differential_injective (surface.isInterior_of_disjoint_boundary hdisjoint)
  isCompact := surface.isCompact

theorem toClosedSurface_carrier (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) :
    (surface.toClosedSurface hdisjoint).carrier = surface.carrier := rfl

theorem toClosedSurface_toSmoothClosedSurface (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) :
    (surface.toClosedSurface hdisjoint).toSmoothClosedSurface = surface := by
  cases surface
  rfl

theorem toClosedSurface_area [T2Space M] (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) (data : SmoothInitialData M) :
    (surface.toClosedSurface hdisjoint).area data = surface.area data := by
  rw [ClosedSurface.area_eq]
  rfl

theorem toClosedSurface_realArea [T2Space M] (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) (data : SmoothInitialData M) :
    (surface.toClosedSurface hdisjoint).realArea data = surface.realArea data := by
  change ((surface.toClosedSurface hdisjoint).area data).toReal = (surface.area data).toReal
  rw [surface.toClosedSurface_area hdisjoint data]

theorem toClosedSurface_encloses (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) {boundary : Set M}
    (hencloses : surface.Encloses boundary) :
    (surface.toClosedSurface hdisjoint).Encloses boundary := by
  obtain ⟨region, hcompact, hboundary, hsurface, hfrontier⟩ := hencloses
  exact ⟨⟨region, hcompact, hboundary, hsurface, hfrontier⟩⟩

end SmoothClosedSurface

namespace ClosedSurface

theorem toSmoothClosedSurface_toClosedSurface (surface : ClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) :
    surface.toSmoothClosedSurface.toClosedSurface hdisjoint = surface := by
  cases surface
  rfl

end ClosedSurface

namespace SmoothInitialData

variable [T2Space M]

theorem minimumEnclosingArea_le_interiorSmooth (data : SmoothInitialData M) :
    data.minimumEnclosingArea ≤ data.minimumInteriorSmoothEnclosingArea := by
  have hcomparison := minimumEnclosingArea_comparison
    (original := data.enclosingSurfaces) (modified := data.interiorSmoothEnclosingSurfaces)
    (originalArea := fun surface => surface.realArea data)
    (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ)) (by norm_num)
    (fun surface _ => surface.realArea_nonneg data) data.interiorSmoothEnclosingSurfaces_nonempty
    (fun surface hsurface => ⟨surface.toClosedSurface hsurface.2,
      surface.toClosedSurface_encloses hsurface.2 hsurface.1, by
        rw [surface.toClosedSurface_realArea hsurface.2 data, one_mul]⟩)
  simpa only [SmoothInitialData.minimumEnclosingArea, minimumInteriorSmoothEnclosingArea, one_mul]
    using hcomparison

theorem minimumSmoothEnclosingArea_eq_previous (data : SmoothInitialData M) :
    data.minimumSmoothEnclosingArea = data.minimumEnclosingArea := by
  apply le_antisymm data.minimumSmoothEnclosingArea_le_previous
  rw [data.minimumSmoothEnclosingArea_eq_interior]
  exact data.minimumEnclosingArea_le_interiorSmooth

theorem minimumInteriorSmoothEnclosingArea_eq_previous (data : SmoothInitialData M) :
    data.minimumInteriorSmoothEnclosingArea = data.minimumInteriorEnclosingArea := by
  have hnonempty : data.interiorEnclosingSurfaces.Nonempty := by
    obtain ⟨surface, hsurface⟩ := data.interiorSmoothEnclosingSurfaces_nonempty
    exact ⟨surface.toClosedSurface hsurface.2,
      surface.toClosedSurface_encloses hsurface.2 hsurface.1, hsurface.2⟩
  apply le_antisymm
  · have hcomparison := minimumEnclosingArea_comparison
      (original := data.interiorSmoothEnclosingSurfaces) (modified := data.interiorEnclosingSurfaces)
      (originalArea := fun surface => surface.realArea data)
      (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ)) (by norm_num)
      (fun surface _ => surface.realArea_nonneg data) hnonempty
      (fun surface hsurface => ⟨surface.toSmoothClosedSurface,
        ⟨surface.toSmoothClosedSurface_encloses hsurface.1, hsurface.2⟩, by
          rw [surface.toSmoothClosedSurface_realArea, one_mul]⟩)
    simpa only [minimumInteriorSmoothEnclosingArea, minimumInteriorEnclosingArea, one_mul]
      using hcomparison
  · have hcomparison := minimumEnclosingArea_comparison
      (original := data.interiorEnclosingSurfaces) (modified := data.interiorSmoothEnclosingSurfaces)
      (originalArea := fun surface => surface.realArea data)
      (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ)) (by norm_num)
      (fun surface _ => surface.realArea_nonneg data) data.interiorSmoothEnclosingSurfaces_nonempty
      (fun surface hsurface => ⟨surface.toClosedSurface hsurface.2,
        ⟨surface.toClosedSurface_encloses hsurface.2 hsurface.1, hsurface.2⟩, by
          rw [surface.toClosedSurface_realArea hsurface.2 data, one_mul]⟩)
    simpa only [minimumInteriorSmoothEnclosingArea, minimumInteriorEnclosingArea, one_mul]
      using hcomparison

theorem minimumEndEnclosingArea_eq_smooth [ConnectedSpace M] (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) :
    data.minimumEndEnclosingArea endChart = data.minimumSmoothEnclosingArea := by
  rw [data.minimumEndEnclosingArea_eq_interior endChart hdecay hcore,
    ← data.minimumInteriorSmoothEnclosingArea_eq_previous, ← data.minimumSmoothEnclosingArea_eq_interior]

end SmoothInitialData

end

end JSPPenrose
