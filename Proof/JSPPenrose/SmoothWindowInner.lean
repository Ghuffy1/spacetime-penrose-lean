import JSPPenrose.SmoothWindowOuter

/-! Inserting a forced inner competitor keeps the prescribed lower bound on the compact inner zone. -/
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


theorem inner_problem (hT : IsCompact T) (hc : IsCompact Z)
    (ha : assigned σ B ⊆ interior T) (hd : Disjoint Z (assigned σ.opposite B))
    (hz : Z ⊆ interior H) (ho : IsOpen V) (ht : T ⊆ V) (hv : V ⊆ interior Z)
    (hi : StrictInner data B σ (fun _ => k)) :
    ∃ g u f, Problem data B σ g u ∧ body g ⊆ interior H ∧
      Separates B σ f ∧ T ⊆ interior (body f) ∧ body f ⊆ interior (body g) ∧
      Upper data σ u (body f) ∧ (∀ p ∈ Z, k ≤ u p) ∧ ∀ p ∉ V, u p ≤ k := by
  have hVZ := hv.trans interior_subset
  have hAT := ha.trans interior_subset
  obtain ⟨g,v,hp,hs,hg,he,hle⟩ := outer_problem hc (hAT.trans (ht.trans hVZ)) hz hd hi
  obtain ⟨f,hf,hfT,hfV⟩ := separate_cut data hT hAT ho ht (hd.mono_left hVZ)
  obtain ⟨j,hj,hj0,hjV,hj'⟩ := wall_forcing hf.toCut data σ k ho
    (fun p hzero => hfV (show f p ≤ 0 from (show f p = 0 from hzero).le))
  let u := fun p => v p + j p
  have ho' (p : M) (ht' : g p = 0) : p ∉ V := fun hm =>
    (show g p < 0 from (hp.toCut.inside data).subset (hs (hVZ hm))).ne ht'
  have hv' (p : M) (hp : p ∉ V) : u p = v p := by simp [u,hjV _ hp]
  refine ⟨g,u,f,⟨hp.toSeparates,hp.level.add hj,?_,?_⟩,hg,hf,by rwa [hf.toCut.inside data],
    hfV.trans (hVZ.trans hs),hf.toCut.upper ?_,?_,fun p hn => (hv' p hn).trans_le (hle p)⟩
  · exact fun z hz => (hp.inner z hz).trans_le (le_add_of_nonneg_right (hj0 z))
  · exact fun p h => (hv' p (ho' p h)).trans_lt (hp.outer p h)
  · intro p h
    have hvz := hVZ (hfV h.le)
    exact (hj' p h).2.le.trans_eq (congrArg (· + j p) (he _ hvz).symm)
  exact fun p hz => (he p hz).symm.trans_le (le_add_of_nonneg_right (hj0 p))

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
