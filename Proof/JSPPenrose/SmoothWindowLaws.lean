import JSPPenrose.SmoothWindowMaximum
import JSPPenrose.SmoothWindowInner

/-! Both smooth barrier conclusions follow from a single prescribed expansion existence statement. -/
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

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable {u v j : M → ℝ}

variable [SigmaCompactSpace M]

variable [ConnectedSpace M] [NoncompactSpace M]


theorem Solvable.laws (h : Solvable data) (hs : SignedSearch data B σ k μ H)
    (hi : StrictInner data B σ (fun _ => k)) :
    SmoothBarrierLaws data B σ k H := by
  refine ⟨h.maximum hs hi,?_⟩
  intro T Z V hT hZ ha hd hz ho ht hv
  obtain ⟨g,u,f,hp,hg,hf,htf,hfg,hup,hlo,hhi⟩ := inner_problem hT hZ ha hd hz ho ht hv hi
  obtain ⟨j,hj⟩ := h B σ g u hp
  have he := hj.greatest _ (hf.region data hfg) hup
  have hu : Upper data σ u (body j) := hj.toCut.upper (fun p h => (hj.equation p h).le)
  exact ⟨body j,hj.region hg,htf.trans (interior_mono he),
    hj.toCut.lower (fun p he hz => (hlo p hz).trans_eq (hj.equation p he).symm),
    fun p _ hp hn => hu.boundAt hp (hhi p hn)⟩

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
