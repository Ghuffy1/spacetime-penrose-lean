import JSPPenrose.SmoothWindowOuter

/-! A maximal smooth solution on the strict outer window gives the largest smooth competitor. -/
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


theorem Solution.region (h : Solution data B σ g u f)
    (hi : body g ⊆ interior H) : SmoothRegionFor B σ H (body f) :=
  h.toSeparates.region data ((h.inside.trans (fun _ hp => (show _ < (0:ℝ) from hp).le)).trans hi)

theorem Solvable.maximum (h : Solvable data) (hs : SignedSearch data B σ k μ H)
    (hi : StrictInner data B σ (fun _ => k)) :
    ∃ E, SmoothRegionFor B σ H E ∧ ExpansionBound data σ.factor k E ∧
      ∀ G, SmoothRegionFor B σ H G → ExpansionBound data σ.factor k G → G ⊆ E := by
  obtain ⟨g,u,hp,hm,hg,hu,hu'⟩ := outer_problem hs.compact_region
    (hs.contains.trans interior_subset) hs.free hs.avoids hi
  obtain ⟨f,hf⟩ := h B σ g u hp
  have hb := hf.toCut.upper (data := data) (σ:=σ) (u:=u)
    (fun p h => (hf.equation p h).le)
  refine ⟨body f,hf.region hg,hb.expansion (fun p _ => hu' p),?_⟩
  intro G he hk
  have he' := hk.subset_region he.compact.isClosed (he.free.trans interior_subset)
  exact hf.greatest _ ⟨he.compact,he'.trans hm,he.contains,he.avoids,he.surface⟩
    (region_upper he hk fun p hp => (hu p (he' hp)).symm.le)

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
