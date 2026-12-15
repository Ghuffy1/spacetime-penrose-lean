import JSPPenrose.ComponentStrip

/-! One connected sheet contains the full asymptotic tail and has a nonempty compact set of terminal labels. -/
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

variable {Z G : SmoothInitialData M} {F O : Set M}

omit [T2Space M] in
theorem HasSheetStrip.component (h : HasSheetStrip data Z U F V C κ) (hw : SheetComponent U W)
    (ha : (W ∩ F).Nonempty) : HasSheetStrip data Z W F V C κ := by
  obtain ⟨S,ts,cs,ms,ks,t2s,ns,⟨L⟩⟩ := h
  let A : TopologicalSpace.Opens S := ⟨_,L.open_labels hw⟩
  have hn : Nonempty A := Set.nonempty_coe_sort.mpr (L.labels_nonempty hw ha)
  have hk : CompactSpace A := isCompact_iff_compactSpace.mp (L.closed_labels hw).isCompact
  exact ⟨A,inferInstance,inferInstance,inferInstance,hk,inferInstance,hn,
    ⟨L.component (SurfaceLabel.ofOpen A hn) hw (SurfaceLabel.ofOpen_target A hn)⟩⟩

variable (P : SelectedPair data B K b μ C)

theorem SelectedPair.proper_region (hb : ((𝓡∂ 3).boundary M).Nonempty) : P.region ≠ univ := by
  obtain ⟨p,hp⟩ := hb
  intro h
  have hi := P.interior (p:=p) (h.symm.subset (mem_univ _))
  exact (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p |>.mp hi <| hp

theorem SelectedPair.component_strip [PreconnectedSpace M] (hb : ((𝓡∂ 3).boundary M).Nonempty)
    (ht : IsConnected Kᶜ) :
    ∃ W : Set M, SheetComponent P.region W ∧ Kᶜ ⊆ W ∧
      HasSheetStrip data P.result W P.trapped K C P.κ := by
  obtain ⟨z,hz⟩ := ht.nonempty
  let W := connectedComponentIn P.region z
  have hw : SheetComponent P.region W := ⟨P.isOpen,z,P.exterior hz,rfl⟩
  exact ⟨W,hw,ht.isPreconnected.subset_connectedComponentIn hz P.exterior,
    (P.strip hb).component hw (hw.attached_nonempty (P.proper_region hb) P.contains_closure)⟩

variable {r : ℝ}

theorem SelectedPair.end_strip [PreconnectedSpace M]
    (P : SelectedPair data B (e.outerTail r)ᶜ b μ C)
    (hb : ((𝓡∂ 3).boundary M).Nonempty) (hr : e.radius ≤ r) :
    ∃ W : Set M, SheetComponent P.region W ∧ e.outerTail r ⊆ W ∧
      HasSheetStrip data P.result W P.trapped (e.outerTail r)ᶜ C P.κ := by
  have hc : IsConnected ((e.outerTail r)ᶜ)ᶜ := by
    rw [compl_compl]
    exact ⟨e.outerTail_nonempty r,e.outerTail_isPreconnected hr⟩
  obtain ⟨W,hw,ht,hs⟩ := P.component_strip hb hc
  rw [compl_compl] at ht
  exact ⟨W,hw,ht,hs⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
