import JSPPenrose.WallExteriorEnd
import JSPPenrose.CutEndArea

/-! The closed exterior of a regular level, allowing whole components of the original boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

structure Section (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] where
  f : X → ℝ
  smooth : C∞ f
  side : Side f
  reg : ∀ x, f x = 0 → mvfderiv (I := 𝓡∂ 3) f x ≠ 0
  compact : IsCompact {x | f x ≤ 0}

namespace Section
variable (P : Section X)

abbrev Outside := Retained P.f

instance charts : ChartedSpace (EuclideanHalfSpace 3) P.Outside :=
  chartedSpace P.f P.smooth P.side P.reg

instance manifold : IsManifold (𝓡∂ 3) ∞ P.Outside :=
  WallExterior.isManifold P.f P.smooth P.side P.reg

theorem level : IsCompact {x | P.f x = 0} :=
  P.compact.of_isClosed_subset (isClosed_eq P.smooth.continuous continuous_const)
    (fun _ hx => le_of_eq hx)

def data (d : SmoothInitialData X) : SmoothInitialData P.Outside :=
  restrictedData P.f P.smooth P.side P.reg d P.level

theorem boundary (x : P.Outside) : (𝓡∂ 3).IsBoundaryPoint x ↔ P.f x.val = 0 :=
  isBoundaryPoint_iff P.f P.smooth P.side P.reg x

theorem positive (x : P.Outside) : (𝓡∂ 3).IsInteriorPoint x ↔ 0 < P.f x.val :=
  isInteriorPoint_iff P.f P.smooth P.side P.reg x

theorem nonpos {x : X} (hx : (𝓡∂ 3).IsBoundaryPoint x) : P.f x ≤ 0 := by
  by_contra! h
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp
    (P.side.pos ⟨x,h.le⟩ h) hx

theorem incl : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : P.Outside → X) :=
  inclusion_smooth P.f P.smooth P.side P.reg

theorem inj (x : P.Outside) : Function.Injective
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : P.Outside → X) x) :=
  inclusion_differential_injective P.f P.smooth P.side P.reg x

theorem closed : IsClosed {x | 0 ≤ P.f x} :=
  isClosed_le continuous_const P.smooth.continuous

theorem emb : Topology.IsClosedEmbedding (Subtype.val : P.Outside → X) :=
  P.closed.isClosedEmbedding_subtypeVal

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
