import JSPPenrose.TaperedSelection

/-! A conditional route from the one-ended rest data to a modified open sheet with both sign barriers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

variable (P : SelectedPair data B K b μ C)

namespace SelectedPair

def region := P.first.region ∩ P.second.region
def outside := outsideSearches data P.k P.k P.H P.A

theorem isOpen : IsOpen P.region := P.first.band.open_sheet.inter P.second.band.open_sheet

theorem interior (hp : p ∈ P.region) : (𝓡∂ 3).IsInteriorPoint p := by
  by_cases hv : p ∈ supportRegion data 1 P.k P.H
  · exact P.first.band.attachment p hp.1 hv
  by_cases hx : p ∈ supportRegion data (-1) P.k P.A
  · exact P.second.band.attachment p hp.2 hx
  exact P.domains.interior (fun hh => hh.elim hv hx)

theorem slack (hp : p ∈ closure P.region) : TraceSlack P.result P.a p :=
  P.joined.slack P.first.band P.second.band P.first.budget P.second.budget P.budget hp

theorem metric (hp : p ∈ closure P.region) (he : p ∈ P.outside) :
    FormError data P.result P.ε p :=
  P.joined.metric P.first.band P.second.band P.first.budget.control P.second.budget.control
    P.accuracy.error.le hp he

theorem off (hp : p ∉ K) : SameNear P.result data p := by
  apply P.joined.off
  rintro (hx|hx)
  · exact hp (P.Hsub (P.first.location hx).2)
  exact hp (P.Asub (P.second.location hx).2)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] {g : SmoothInitialData N}
    {Ω : Set N} {R : SheetReflection g} {S : ClosedSurface N} {c c' : SmoothCoordinateChart N}
    {r₁ r₂ rate : ℝ}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap

theorem sheet_budget (Q : SheetMap g P.result Ω P.region P.outside)
    (hhalf : SmoothHalf R Ω S c) (geom : PreparedHeightGeometry g c c' r₁ r₂ rate) :
    TraceBudget g P.a ∧ Nonempty (SeparatedSign g Ω data 1 P.a) ∧
      Nonempty (SeparatedSign g Ω data (-1) P.a) :=
  P.joined.strict_sheet_budget P.domains Q hhalf geom P.budget P.core P.width
    P.threshold P.threshold P.first.band P.second.band P.first.budget P.second.budget

end SelectedPair

theorem RestExterior.regular_selection [ConnectedSpace M] [SigmaCompactSpace M] {m : ℝ}
    (h : RestExterior data e m) :
    ∃ r > e.radius, ∃ B f b μ, SearchParameters data B f (e.outerTail r)ᶜ b μ ∧
      (SearchRegularity data B (e.outerTail r)ᶜ b μ →
        ∀ C > (1:ℝ), Nonempty (SelectedPair data B (e.outerTail r)ᶜ b μ C)) := by
  obtain ⟨r,hr,J,g,w,u,hs⟩ := h.search_parameters
  obtain ⟨a,ha⟩ := trace_allowance h.margin h.support
  exact ⟨r,hr,J,g,w,u,hs,fun hf _ hc => hs.select_pair hf hc h.margin ha⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
