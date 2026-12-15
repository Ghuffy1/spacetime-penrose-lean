import JSPPenrose.SelectedCompression
import JSPPenrose.TraceBudgetReduction

/-! The selected regular pair supplies every field of the trace-budget preparation. -/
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

variable [ConnectedSpace M] {m r : ℝ} {c : ℝ≥0}

theorem SelectedPair.preparation
    (P : SelectedPair data B (e.outerTail r)ᶜ b μ c)
    (h : RestExterior data e m) (hr : e.radius ≤ r) :
    Nonempty (BudgetPreparation data m c) := by
  obtain ⟨W,hw,ht,S,ts,cs,ms,ks,t2s,ns,L,δ,hδ⟩ := P.mirror h.boundary hr
  let D := L.mirror (P.side hw) hδ
  have hK := e.isCompact_compl_outerTail data h.decay (h.boundary.mono e.boundary_subset) hr
  obtain ⟨ex,⟨R,_,a,ha,hg⟩,⟨s,hs,h₃⟩,hf,he⟩ := P.prepared_twins D hr ht h
  obtain ⟨T,hT,⟨j⟩⟩ := L.smooth_seam D (P.side hw) hr ht
  obtain ⟨hp,⟨hb⟩,⟨hw'⟩⟩ := P.sheet_budget (P.sheetMap hw D) hT hg
  have ht' : ((e.outerTail r)ᶜ)ᶜ ⊆ W := by simpa only [compl_compl] using ht
  obtain ⟨A,hA,hS,hC⟩ := P.compression hw D L hδ (Subset.refl _) hK ht' (T:=T) j
  have hh : BudgetGeometry D.doubled data m c :=
    ⟨D.twin hr false,D.twin hr true,D.reflection,D.half false,T,R,R,a,s,P.a,
      ex,hg,ha,hs,h₃,hf,hT,hp,hb,hw',A,D.port false,hA,hS,hC,he⟩
  exact ⟨{Y := D.Double,background := D.doubled,construction := hh}⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
