module

public import JSPPenrose.InteriorSurfaceCorrespondence
public import JSPPenrose.TrappedEnclosure
public import JSPPenrose.BoundaryNormal

/-!
Marginality of the original manifold boundary and outermostness against
nonempty smooth regular compact enclosures. The normal fields are obtained
from the metric and the enclosing regions. Smooth comparison surfaces and
their chart-normal-form representations give equivalent conditions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def HasMarginalBoundary (data : SmoothInitialData M) : Prop :=
  data.boundarySurface.IsComponentwiseMarginal data data.boundaryUnitNormal

theorem hasMarginalBoundary_iff_exists_signs (data : SmoothInitialData M) :
    data.HasMarginalBoundary ↔
      ∃ signs : ConnectedComponents (BoundaryPoint M) → HorizonSign,
        ∀ point : BoundaryPoint M,
          data.boundaryUnitNormal.nullExpansion (signs (ConnectedComponents.mk point)) point = 0 :=
  data.boundarySurface.isComponentwiseMarginal_iff_exists_signs data data.boundaryUnitNormal

theorem hasMarginalBoundary_iff_component_expansions (data : SmoothInitialData M) :
    data.HasMarginalBoundary ↔
      ∀ component : ConnectedComponents (BoundaryPoint M),
        (∀ point : BoundaryPoint M, ConnectedComponents.mk point = component →
          data.boundaryUnitNormal.nullExpansion .future point = 0) ∨
        (∀ point : BoundaryPoint M, ConnectedComponents.mk point = component →
          data.boundaryUnitNormal.nullExpansion .past point = 0) := by
  constructor
  · intro h component
    obtain ⟨sign, hsign⟩ := h component
    cases sign with
    | future => exact Or.inl hsign
    | past => exact Or.inr hsign
  · intro h component
    rcases h component with hfuture | hpast
    · exact ⟨.future, hfuture⟩
    · exact ⟨.past, hpast⟩

theorem hasMarginalBoundary_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.HasMarginalBoundary ↔ data.HasMarginalBoundary :=
  data.boundarySurface.isComponentwiseMarginal_timeReverse data data.boundaryUnitNormal

theorem hasMarginalBoundary_of_boundary_empty (data : SmoothInitialData M)
    (hboundary : (𝓡∂ 3).boundary M = ∅) : data.HasMarginalBoundary := by
  refine data.hasMarginalBoundary_iff_exists_signs.mpr ⟨fun _ => .future, ?_⟩
  intro point
  have hfalse : False := by
    simpa only [hboundary, Set.mem_empty_iff_false] using point.property
  exact hfalse.elim

theorem HasMarginalBoundary.weaklyTrapped {data : SmoothInitialData M}
    (hmarginal : data.HasMarginalBoundary) :
    data.boundarySurface.IsComponentwiseWeaklyTrapped data data.boundaryUnitNormal :=
  ClosedSurface.IsComponentwiseMarginal.weaklyTrapped hmarginal

def HasWeaklyTrappedSmoothEnclosure (data : SmoothInitialData M) : Prop :=
  ∃ (surface : SmoothClosedSurface M)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier)
    (enclosure : CompactEnclosure (surface.toClosedSurface hdisjoint) ((𝓡∂ 3).boundary M))
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier),
    surface.carrier.Nonempty ∧
      (surface.toClosedSurface hdisjoint).IsComponentwiseWeaklyTrapped data
        (enclosure.outwardNormal data hregular hfrontier
          (surface.isInterior_of_disjoint_boundary hdisjoint))

theorem hasWeaklyTrappedSmoothEnclosure_iff_regular (data : SmoothInitialData M) :
    data.HasWeaklyTrappedSmoothEnclosure ↔
      HasWeaklyTrappedRegularEnclosure data ((𝓡∂ 3).boundary M) := by
  constructor
  · rintro ⟨surface, hdisjoint, enclosure, hregular, hfrontier, hnonempty, htrapped⟩
    exact ⟨surface.toClosedSurface hdisjoint, enclosure, hregular, hfrontier,
      surface.isInterior_of_disjoint_boundary hdisjoint, hnonempty, hdisjoint, htrapped⟩
  · rintro ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, htrapped⟩
    refine ⟨surface.toSmoothClosedSurface, hdisjoint, ?_⟩
    cases surface
    exact ⟨enclosure, hregular, hfrontier, hnonempty, htrapped⟩

theorem hasWeaklyTrappedSmoothEnclosure_iff_end [T2Space M] [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    data.HasWeaklyTrappedSmoothEnclosure ↔
      HasWeaklyTrappedEndEnclosure data ((𝓡∂ 3).boundary M) endChart := by
  rw [data.hasWeaklyTrappedSmoothEnclosure_iff_regular,
    hasWeaklyTrappedEndEnclosure_iff_regular data ((𝓡∂ 3).boundary M) endChart hdecay hcore]

theorem hasWeaklyTrappedSmoothEnclosure_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.HasWeaklyTrappedSmoothEnclosure ↔ data.HasWeaklyTrappedSmoothEnclosure := by
  rw [data.timeReverse.hasWeaklyTrappedSmoothEnclosure_iff_regular,
    data.hasWeaklyTrappedSmoothEnclosure_iff_regular,
    hasWeaklyTrappedRegularEnclosure_timeReverse]

def HasOutermostBoundary (data : SmoothInitialData M) : Prop :=
  ¬ data.HasWeaklyTrappedSmoothEnclosure

theorem hasOutermostBoundary_iff_regular (data : SmoothInitialData M) :
    data.HasOutermostBoundary ↔
      ¬ HasWeaklyTrappedRegularEnclosure data ((𝓡∂ 3).boundary M) :=
  not_congr data.hasWeaklyTrappedSmoothEnclosure_iff_regular

theorem hasOutermostBoundary_iff_end [T2Space M] [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    data.HasOutermostBoundary ↔
      ¬ HasWeaklyTrappedEndEnclosure data ((𝓡∂ 3).boundary M) endChart :=
  not_congr (data.hasWeaklyTrappedSmoothEnclosure_iff_end endChart hdecay hcore)

theorem hasOutermostBoundary_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.HasOutermostBoundary ↔ data.HasOutermostBoundary :=
  not_congr data.hasWeaklyTrappedSmoothEnclosure_timeReverse

theorem HasOutermostBoundary.positive_expansions {data : SmoothInitialData M}
    (houtermost : data.HasOutermostBoundary) (surface : ClosedSurface M)
    (enclosure : CompactEnclosure surface ((𝓡∂ 3).boundary M))
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hnonempty : surface.carrier.Nonempty)
    (hdisjoint : Disjoint ((𝓡∂ 3).boundary M) surface.carrier) :
    ∃ component : ConnectedComponents surface.carrier, ∀ sign : HorizonSign,
      ∃ point : surface.carrier, ConnectedComponents.mk point = component ∧
        0 < (enclosure.outwardNormal data hregular hfrontier hinterior).nullExpansion sign point := by
  have hnot : ¬ surface.IsComponentwiseWeaklyTrapped data
      (enclosure.outwardNormal data hregular hfrontier hinterior) := by
    intro htrapped
    exact (data.hasOutermostBoundary_iff_regular.mp houtermost)
      ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, htrapped⟩
  simp only [ClosedSurface.IsComponentwiseWeaklyTrapped] at hnot
  push Not at hnot
  exact hnot

end

end JSPPenrose.SmoothInitialData
