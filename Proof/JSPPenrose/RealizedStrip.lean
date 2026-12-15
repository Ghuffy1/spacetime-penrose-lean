import JSPPenrose.TaperedSheetStrip
import JSPPenrose.SheetStripTransfer
import JSPPenrose.RealizedBudgetBand

/-! Each nonempty signed insertion supplies a full strip in the joined data. -/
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

def HasSheetStrip (data Z : SmoothInitialData M) (U F V : Set M) (C κ : ℝ) : Prop :=
  ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace SurfacePoint S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : Nonempty S),
      Nonempty (SheetStrip data Z U F V C κ S)

omit [T2Space M] in
theorem HasSheetStrip.mono (h : HasSheetStrip data Z U F V C κ) (hv : V ⊆ W) :
    HasSheetStrip data Z U F W C κ := by
  obtain ⟨S,ts,cs,ms,ks,hs,ns,⟨L⟩⟩ := h
  exact ⟨S,ts,cs,ms,ks,hs,ns,⟨{ L with location := L.location.trans hv }⟩⟩

theorem BandModel.outside (h : BandModel data σ k Δ a μ η ε H G U O) :
    (supportRegion data σ.factor k H)ᶜ ⊆ U := by
  cases h with
  | empty _ => exact subset_univ _
  | tapered _ _ => exact subset_union_left

theorem BandModel.strip (h : BandModel data σ k Δ a μ η ε H G U O)
    (hc : StripAccuracy C κ η ε) (hg : ∀ p ∈ O, SameNear Z G p) :
    (supportRegion data σ.factor k H = ∅ ∧ U = univ) ∨
    HasSheetStrip data Z U (supportRegion data σ.factor k H) O C κ := by
  cases h with
  | empty he => exact Or.inl ⟨he,rfl⟩
  | @tapered S ts cs ms ks hs ns Y X T R D cap hr hw hD J =>
    obtain ⟨A⟩ := J.profile.uniform_depth hD
    obtain ⟨L⟩ := J.sheet_strip A hc
    exact Or.inr ⟨S,ts,cs,ms,ks,hs,ns,⟨L.transfer hg⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
