module

public import JSPPenrose.TrappedEnclosure

/-!
For enclosing surfaces disjoint from the original boundary, restricting the
area infimum to regular enclosures with connected end-facing exterior leaves
the infimum unchanged. Approximation of surfaces that touch the original
boundary is a separate step in identifying the full target area.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace ClosedSurface

theorem isInterior_of_disjoint_boundary (surface : ClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) (point : surface.carrier) :
    (𝓡∂ 3).IsInteriorPoint (point : M) := by
  apply (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point.val |>.mpr
  exact fun hboundary => Set.disjoint_left.mp hdisjoint hboundary point.property

theorem disjoint_boundary_of_isInterior (surface : ClosedSurface M)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    Disjoint ((𝓡∂ 3).boundary M) surface.carrier := by
  apply Set.disjoint_left.mpr
  intro point hboundary hsurface
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp
    (hinterior ⟨point, hsurface⟩) hboundary

end ClosedSurface

namespace SmoothInitialData

variable [T2Space M]

def interiorEnclosingSurfaces (data : SmoothInitialData M) : Set (ClosedSurface M) :=
  {surface | surface ∈ data.enclosingSurfaces ∧ Disjoint ((𝓡∂ 3).boundary M) surface.carrier}

def endEnclosingSurfaces (_data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    Set (ClosedSurface M) :=
  {surface | Nonempty (EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)}

def minimumInteriorEnclosingArea (data : SmoothInitialData M) : ℝ :=
  JSPPenrose.minimumEnclosingArea data.interiorEnclosingSurfaces (fun surface => surface.realArea data)

def minimumEndEnclosingArea (data : SmoothInitialData M) (endChart : AsymptoticEnd M) : ℝ :=
  JSPPenrose.minimumEnclosingArea (data.endEnclosingSurfaces endChart)
    (fun surface => surface.realArea data)

omit [T2Space M] in
theorem endEnclosingSurfaces_subset_interior (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) :
    data.endEnclosingSurfaces endChart ⊆ data.interiorEnclosingSurfaces := by
  rintro surface ⟨enclosure⟩
  exact ⟨enclosure.surface_encloses, surface.disjoint_boundary_of_isInterior enclosure.isInterior⟩

theorem exists_endEnclosingSurface_area_le [ConnectedSpace M] (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) (surface : ClosedSurface M)
    (hsurface : surface ∈ data.interiorEnclosingSurfaces) :
    ∃ active ∈ data.endEnclosingSurfaces endChart, active.realArea data ≤ surface.realArea data := by
  rcases hsurface with ⟨hencloses, hdisjoint⟩
  obtain ⟨enclosure⟩ := hencloses
  obtain ⟨active, endEnclosure, _, harea, _⟩ := enclosure.exists_endEnclosure endChart data hdecay hcore
    (surface.isInterior_of_disjoint_boundary hdisjoint) hdisjoint
  exact ⟨active, ⟨endEnclosure⟩, harea⟩

theorem endEnclosingSurfaces_nonempty_iff [ConnectedSpace M] (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) :
    (data.endEnclosingSurfaces endChart).Nonempty ↔ data.interiorEnclosingSurfaces.Nonempty := by
  constructor
  · rintro ⟨surface, hsurface⟩
    exact ⟨surface, data.endEnclosingSurfaces_subset_interior endChart hsurface⟩
  · rintro ⟨surface, hsurface⟩
    obtain ⟨active, hactive, _⟩ :=
      data.exists_endEnclosingSurface_area_le endChart hdecay hcore surface hsurface
    exact ⟨active, hactive⟩

theorem minimumEndEnclosingArea_eq_interior [ConnectedSpace M] (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) :
    data.minimumEndEnclosingArea endChart = data.minimumInteriorEnclosingArea := by
  by_cases hnonempty : data.interiorEnclosingSurfaces.Nonempty
  · have hendNonempty := (data.endEnclosingSurfaces_nonempty_iff endChart hdecay hcore).mpr hnonempty
    apply le_antisymm
    · have hcomparison := minimumEnclosingArea_comparison
        (original := data.endEnclosingSurfaces endChart)
        (modified := data.interiorEnclosingSurfaces)
        (originalArea := fun surface => surface.realArea data)
        (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ))
        (by norm_num) (fun surface _ => surface.realArea_nonneg data) hnonempty
        (fun surface hsurface => by
          obtain ⟨active, hactive, harea⟩ :=
            data.exists_endEnclosingSurface_area_le endChart hdecay hcore surface hsurface
          exact ⟨active, hactive, by simpa only [one_mul] using harea⟩)
      simpa +instances only [one_mul, minimumEndEnclosingArea, minimumInteriorEnclosingArea] using hcomparison
    · have hcomparison := minimumEnclosingArea_comparison
        (original := data.interiorEnclosingSurfaces)
        (modified := data.endEnclosingSurfaces endChart)
        (originalArea := fun surface => surface.realArea data)
        (modifiedArea := fun surface => surface.realArea data) (factor := (1 : ℝ))
        (by norm_num) (fun surface _ => surface.realArea_nonneg data) hendNonempty
        (fun surface hsurface => ⟨surface, data.endEnclosingSurfaces_subset_interior endChart hsurface,
          by simp⟩)
      simpa +instances only [one_mul, minimumEndEnclosingArea, minimumInteriorEnclosingArea] using hcomparison
  · have hinteriorEmpty : data.interiorEnclosingSurfaces = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hnonempty
    have hendEmpty : data.endEnclosingSurfaces endChart = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨surface, hsurface⟩
      exact hnonempty ⟨surface, data.endEnclosingSurfaces_subset_interior endChart hsurface⟩
    simp [minimumEndEnclosingArea, minimumInteriorEnclosingArea, JSPPenrose.minimumEnclosingArea,
      enclosingAreas, hinteriorEmpty, hendEmpty]

theorem minimumEndEnclosingArea_eq_interior_of_boundary_nonempty [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M) (hdecay : endChart.HasRequiredDecay data)
    (hboundary : ((𝓡∂ 3).boundary M).Nonempty) :
    data.minimumEndEnclosingArea endChart = data.minimumInteriorEnclosingArea :=
  data.minimumEndEnclosingArea_eq_interior endChart hdecay (hboundary.mono endChart.boundary_subset)

end SmoothInitialData

end

end JSPPenrose
