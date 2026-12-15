import JSPPenrose.SelectedMirror
import JSPPenrose.MirrorSideMap

/-! The cover, trace estimate and comparison map on the reflected end component. -/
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

variable (h : SheetComponent P.region W) (D : MirrorCollar P.result W)

namespace SelectedPair

def sheetMap : SheetMap D.doubled P.result (D.half false) P.region P.outside where
  patch := D.original
  fold := D.folded
  source := fun _ hz => D.half_source (subset_closure hz)
  open_side := D.half_open false
  agrees := fun _ hz => (D.half_port (subset_closure hz)).symm
  image := fun _ hz => h.subset (D.half_fold hz)
  away := fun z hz hf => (D.half_mem hz).mpr (h.relative (D.fold_mem z) (P.contains hf))

include h in
theorem double_budget : TraceBudget D.doubled P.a :=
  (P.sheetMap h D).trace_budget (R:=D.reflection)
    (fun _ hp => P.interior hp) (fun _ hp => P.slack hp) P.budget.1 D.all_inside
    (fun z => D.cover_closure z false)

theorem exists_double [PreconnectedSpace M] {r : ℝ}
    (P : SelectedPair data B (e.outerTail r)ᶜ b μ C)
    (hb : ((𝓡∂ 3).boundary M).Nonempty) (hr : e.radius ≤ r) :
    ∃ W : Set M, SheetComponent P.region W ∧ e.outerTail r ⊆ W ∧
      ∃ D : MirrorCollar P.result W, TraceBudget D.doubled P.a ∧
        Nonempty (SheetMap D.doubled P.result (D.half false) P.region P.outside) ∧
        IsConnected (D.half false) ∧ (frontier (D.half false)).Nonempty := by
  obtain ⟨W,hw,ht,S,ts,cs,ms,ks,t2s,ns,L,δ,hδ⟩ := P.mirror hb hr
  let D := L.mirror (P.side hw) hδ
  exact ⟨W,hw,ht,D,P.double_budget hw D,⟨P.sheetMap hw D⟩,D.half_connected _,
    D.half_frontier_nonempty _⟩

end SelectedPair

end JSPPenrose.FixedProfileJet.ExhaustionData
