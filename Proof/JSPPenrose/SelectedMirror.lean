import JSPPenrose.MirrorCollar

/-! Every selected end component admits a smooth two-sided reflection collar. -/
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

theorem SelectedPair.side (h : SheetComponent P.region W) : ExteriorSide W P.trapped :=
  ⟨h.open_side,h.connected,fun _ hp => P.interior (h.subset hp),
    fun _ hp hv => h.relative hp (P.contains_closure hv)⟩

theorem SelectedPair.mirror [PreconnectedSpace M] {r : ℝ}
    (P : SelectedPair data B (e.outerTail r)ᶜ b μ C)
    (hb : ((𝓡∂ 3).boundary M).Nonempty) (hr : e.radius ≤ r) :
    ∃ W : Set M, SheetComponent P.region W ∧ e.outerTail r ⊆ W ∧
      ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace SurfacePoint S)
        (_ : IsManifold (𝓡 2) ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : Nonempty S)
        (L : SheetStrip data P.result W P.trapped (e.outerTail r)ᶜ C P.κ S) (δ : ℝ),
        L.RoomSize δ := by
  obtain ⟨W,hw,ht,S,ts,cs,ms,ks,t2s,ns,⟨L⟩⟩ := P.end_strip hb hr
  exact ⟨W,hw,ht,S,ts,cs,ms,ks,t2s,ns,L,L.room_size⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
