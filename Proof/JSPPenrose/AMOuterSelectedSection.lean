import JSPPenrose.AMOuterPhaseSection
import JSPPenrose.CutSectionScore

/-! Smooth compact section representing the selected minimizing region, including all retained boundary components. -/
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

variable {E S : Set X} {x : X} {f g : X → ℝ}

open Moments TopologicalSpace
variable [ConnectedSpace X] {W : CompactExhaustion X}

theorem selected_zero_trace (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W)
    (ht : Moments.Selected hb t) : ZeroTrace d (Joint.region hb t) := by
  intro p hi hs
  obtain ⟨g,hg,_,h₀⟩ := ht.free hi hs
  exact (freeTrace_at hi hg).trans h₀

theorem selected_section (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W)
    (ht : Moments.Selected hb t) (hc : IsCompact (phase d (Joint.region hb t))) :
    ∃ P : Section X, P.Represents hb t ∧
      (∀ x, P.f x ≤ 0 ↔ x ∈ phase d (Joint.region hb t) ∪ (𝓡∂ 3).boundary X) ∧
      (∀ x, 0 ≤ P.f x ↔ x ∈ phase d (Joint.region hb t)ᶜ) := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hs := boundary_free e (Joint.minimum hb t) (selected_zero_trace hb t ht) (σ:=σ) hθ
  obtain ⟨P,ha,hp⟩ := phase_section e (Joint.optimal hb t) hs hc
  refine ⟨P,⟨?_,?_⟩,ha,hp⟩
  · have hi : surface d (Joint.region hb t) ⊆ (𝓡∂ 3).interior X :=
      fun _ hx => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
        fun he => disjoint_left.mp hs he hx
    apply (free_rep (Joint.optimal hb t) hi).trans
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (d.volume_boundary e)] with x hx
    exact (ha x).trans (or_iff_left hx) |>.symm
  intro x hi hz
  exact ⟨((ha x).mp hz.le).resolve_right
    (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mp hi), (hp x).mp hz.ge⟩

end Robinson.Cuts
end JSPPenrose.FixedProfileJet.ExhaustionData
