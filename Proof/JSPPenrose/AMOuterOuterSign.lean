import JSPPenrose.AMOuterDoubleEnclosure
import JSPPenrose.OriginalBoundaryConditions

/-! The two readings of outermostness, allowing either a separate sign on each
component or just one sign for the whole surface, both exclude a connected
doubly marginal end enclosure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.SmoothInitialData

open Manifold Set FixedProfileJet.ExhaustionData.Robinson.Cuts
open scoped Topology ContDiff Manifold
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {e : AsymptoticEnd X}

/-- No nonempty smooth closed surface enclosing the boundary in the interior
is weakly outer trapped for a single choice of future or past on the entire surface. -/
def HasUniformOutermostBoundary (d : SmoothInitialData X) : Prop :=
  ¬ ∃ (C : ClosedSurface X) (R : CompactEnclosure C ((𝓡∂ 3).boundary X))
    (hr : closure (interior R.region) = R.region) (hf : frontier R.region = C.carrier)
    (hi : ∀ x : C.carrier, (𝓡∂ 3).IsInteriorPoint (x : X)),
    C.carrier.Nonempty ∧ Disjoint ((𝓡∂ 3).boundary X) C.carrier ∧
    ∃ s : HorizonSign, ∀ x : C.carrier, (R.outwardNormal d hr hf hi).nullExpansion s x ≤ 0

/-- The still weaker test restricted to connected surfaces whose exterior
is connected and contains a whole tail of the distinguished end. -/
def NoConnectedWeaklyTrappedEndEnclosure (d : SmoothInitialData X)
    (e : AsymptoticEnd X) : Prop :=
  ¬ ∃ (C : ClosedSurface X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e),
    IsConnected C.carrier ∧ Disjoint ((𝓡∂ 3).boundary X) C.carrier ∧
    ∃ s : HorizonSign, ∀ x : C.carrier, (R.outwardNormal d).nullExpansion s x ≤ 0

theorem HasOutermostBoundary.uniform (h : d.HasOutermostBoundary) :
    d.HasUniformOutermostBoundary := by
  rintro ⟨C,R,hr,hf,hi,hn,hd,s,hs⟩
  exact (d.hasOutermostBoundary_iff_regular.mp h)
    ⟨C,R,hr,hf,hi,hn,hd,fun _ => ⟨s,fun x _ => hs x⟩⟩

theorem HasUniformOutermostBoundary.connected (h : d.HasUniformOutermostBoundary)
    (e : AsymptoticEnd X) : d.NoConnectedWeaklyTrappedEndEnclosure e := by
  rintro ⟨C,R,hc,hd,s,hs⟩
  exact h ⟨C,R.toCompactEnclosure,R.regular,R.frontier_eq,R.isInterior,hc.nonempty,hd,s,hs⟩

theorem NoConnectedWeaklyTrappedEndEnclosure.no_double
    (h : d.NoConnectedWeaklyTrappedEndEnclosure e) : ¬ DoubleEnclosure d e := by
  rintro ⟨C,R,hc,hd,hs⟩
  exact h ⟨C,R,hc,hd,.future,fun x => (hs .future x).le⟩

theorem HasUniformOutermostBoundary.no_double (h : d.HasUniformOutermostBoundary)
    (e : AsymptoticEnd X) : ¬ DoubleEnclosure d e :=
  (h.connected e).no_double

theorem HasOutermostBoundary.no_double (h : d.HasOutermostBoundary)
    (e : AsymptoticEnd X) : ¬ DoubleEnclosure d e :=
  h.uniform.no_double e

end JSPPenrose.SmoothInitialData
