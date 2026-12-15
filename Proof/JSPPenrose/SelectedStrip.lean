import JSPPenrose.SumSheetStrip
import JSPPenrose.SelectedSheet

/-! A strip covers the entire attachment for any mix of signs and on the unmodified data away from the core. -/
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

def trapped := supportRegion data 1 P.k P.H ∪ supportRegion data (-1) P.k P.A

theorem left_location : supportRegion data 1 P.k P.H ⊆ P.V ∩ K :=
  subset_inter P.left ((P.domains.future.free.trans interior_subset).trans P.Hsub)

theorem right_location : supportRegion data (-1) P.k P.A ⊆ P.W ∩ K :=
  subset_inter P.right ((P.domains.past.free.trans interior_subset).trans P.Asub)

theorem trapped_compact : IsCompact P.trapped :=
  P.domains.future.compact_region.union P.domains.past.compact_region

theorem trapped_subset : P.trapped ⊆ K :=
  union_subset (P.left_location.trans inter_subset_right) (P.right_location.trans inter_subset_right)

theorem boundary_trapped : (𝓡∂ 3).boundary M ⊆ P.trapped :=
  P.domains.cover.trans (union_subset_union interior_subset interior_subset)

theorem contains : P.trappedᶜ ⊆ P.region := by
  intro p hp
  exact ⟨P.first.model.outside (fun h => hp (Or.inl h)),
    P.second.model.outside (fun h => hp (Or.inr h))⟩

theorem exterior : Kᶜ ⊆ P.region := (compl_subset_compl.mpr P.trapped_subset).trans P.contains

theorem strip (hb : ((𝓡∂ 3).boundary M).Nonempty) :
    HasSheetStrip data P.result P.region P.trapped K C P.κ := by
  let F := supportRegion data 1 P.k P.H
  let G := supportRegion data (-1) P.k P.A
  have h₁ : (F = ∅ ∧ P.first.region = univ) ∨
      HasSheetStrip data P.result P.first.region F P.first.support C P.κ :=
    P.first.model.strip P.accuracy P.joined.left
  have h₂ : (G = ∅ ∧ P.second.region = univ) ∨
      HasSheetStrip data P.result P.second.region G P.second.support C P.κ :=
    P.second.model.strip P.accuracy P.joined.right
  have hv : P.first.support ⊆ P.V ∩ K :=
    fun _ hp => ⟨(P.first.location hp).1,P.Hsub (P.first.location hp).2⟩
  have hw : P.second.support ⊆ P.W ∩ K :=
    fun _ hp => ⟨(P.second.location hp).1,P.Asub (P.second.location hp).2⟩
  change HasSheetStrip data P.result (P.first.region ∩ P.second.region) (F ∪ G) K C P.κ
  rcases h₁ with ⟨hf,he⟩|h₁
  · rw [he,univ_inter,hf,empty_union]
    rcases h₂ with ⟨hg,_⟩|h₂
    · have hn : (F ∪ G).Nonempty := hb.mono P.boundary_trapped
      simp [hf,hg] at hn
    exact h₂.mono (hw.trans inter_subset_right)
  rcases h₂ with ⟨hg,he⟩|h₂
  · rw [he,inter_univ,hg,union_empty]
    exact h₁.mono (hv.trans inter_subset_right)
  exact ((h₁.mono hv).combine (h₂.mono hw) (P.sep.mono inter_subset_left inter_subset_left)
    P.left_location P.right_location P.first.model.outside P.second.model.outside).mono
      (union_subset inter_subset_right inter_subset_right)

end SelectedPair

end JSPPenrose.FixedProfileJet.ExhaustionData
