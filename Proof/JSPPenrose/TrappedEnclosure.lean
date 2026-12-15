module

public import JSPPenrose.EndEnclosure

/-!
Weakly trapped regular enclosures reduce to enclosures whose connected
exterior contains the selected end. The componentwise choice of horizon sign
and the existence predicates are invariant under reversal of the initial data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem CompactEnclosure.outwardNormal_timeReverse {surface : ClosedSurface M} {boundary : Set M}
    (enclosure : CompactEnclosure surface boundary) (data : SmoothInitialData M)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    enclosure.outwardNormal data.timeReverse hregular hfrontier hinterior =
      (enclosure.outwardNormal data hregular hfrontier hinterior).timeReverse := by
  apply EmbeddedSurface.UnitNormalField.ext_value
  intro point
  rfl

theorem EndEnclosure.outwardNormal_timeReverse {surface : ClosedSurface M} {boundary : Set M}
    {endChart : AsymptoticEnd M} (enclosure : EndEnclosure surface boundary endChart)
    (data : SmoothInitialData M) :
    enclosure.outwardNormal data.timeReverse = (enclosure.outwardNormal data).timeReverse :=
  enclosure.toCompactEnclosure.outwardNormal_timeReverse data enclosure.regular enclosure.frontier_eq
    enclosure.isInterior

def HasWeaklyTrappedRegularEnclosure (data : SmoothInitialData M) (boundary : Set M) : Prop :=
  ∃ (surface : ClosedSurface M) (enclosure : CompactEnclosure surface boundary)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)),
    surface.carrier.Nonempty ∧ Disjoint boundary surface.carrier ∧ surface.IsComponentwiseWeaklyTrapped data
      (enclosure.outwardNormal data hregular hfrontier hinterior)

def HasWeaklyTrappedEndEnclosure (data : SmoothInitialData M) (boundary : Set M)
    (endChart : AsymptoticEnd M) : Prop :=
  ∃ (surface : ClosedSurface M) (enclosure : EndEnclosure surface boundary endChart),
    surface.carrier.Nonempty ∧ Disjoint boundary surface.carrier ∧
      surface.IsComponentwiseWeaklyTrapped data (enclosure.outwardNormal data)

theorem hasWeaklyTrappedEndEnclosure_iff_regular [T2Space M] [ConnectedSpace M]
    (data : SmoothInitialData M) (boundary : Set M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    HasWeaklyTrappedEndEnclosure data boundary endChart ↔
      HasWeaklyTrappedRegularEnclosure data boundary := by
  constructor
  · rintro ⟨surface, enclosure, hnonempty, hdisjoint, htrapped⟩
    exact ⟨surface, enclosure.toCompactEnclosure, enclosure.regular, enclosure.frontier_eq,
      enclosure.isInterior, hnonempty, hdisjoint, htrapped⟩
  · rintro ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, htrapped⟩
    obtain ⟨active, endEnclosure, hactiveNonempty, hsubset, _, hactive⟩ :=
      enclosure.exists_nonempty_weaklyTrapped_endEnclosure endChart data hdecay hcore hregular hfrontier
        hinterior hdisjoint hnonempty htrapped
    exact ⟨active, endEnclosure, hactiveNonempty, hdisjoint.mono_right hsubset, hactive⟩

theorem hasWeaklyTrappedRegularEnclosure_timeReverse (data : SmoothInitialData M)
    (boundary : Set M) :
    HasWeaklyTrappedRegularEnclosure data.timeReverse boundary ↔
      HasWeaklyTrappedRegularEnclosure data boundary := by
  constructor
  · rintro ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, htrapped⟩
    refine ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, ?_⟩
    rw [enclosure.outwardNormal_timeReverse] at htrapped
    exact (surface.isComponentwiseWeaklyTrapped_timeReverse data
      (enclosure.outwardNormal data hregular hfrontier hinterior)).mp htrapped
  · rintro ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, htrapped⟩
    refine ⟨surface, enclosure, hregular, hfrontier, hinterior, hnonempty, hdisjoint, ?_⟩
    rw [enclosure.outwardNormal_timeReverse]
    exact (surface.isComponentwiseWeaklyTrapped_timeReverse data
      (enclosure.outwardNormal data hregular hfrontier hinterior)).mpr htrapped

theorem hasWeaklyTrappedEndEnclosure_timeReverse (data : SmoothInitialData M)
    (boundary : Set M) (endChart : AsymptoticEnd M) :
    HasWeaklyTrappedEndEnclosure data.timeReverse boundary endChart ↔
      HasWeaklyTrappedEndEnclosure data boundary endChart := by
  constructor
  · rintro ⟨surface, enclosure, hnonempty, hdisjoint, htrapped⟩
    refine ⟨surface, enclosure, hnonempty, hdisjoint, ?_⟩
    rw [enclosure.outwardNormal_timeReverse] at htrapped
    exact (surface.isComponentwiseWeaklyTrapped_timeReverse data (enclosure.outwardNormal data)).mp htrapped
  · rintro ⟨surface, enclosure, hnonempty, hdisjoint, htrapped⟩
    refine ⟨surface, enclosure, hnonempty, hdisjoint, ?_⟩
    rw [enclosure.outwardNormal_timeReverse]
    exact (surface.isComponentwiseWeaklyTrapped_timeReverse data (enclosure.outwardNormal data)).mpr htrapped

end

end JSPPenrose
