import JSPPenrose.TaperedBudgetBand
import JSPPenrose.SmoothSearchFront
import JSPPenrose.SearchEmptyBand

/-! Select the trace cost after the front and tube have been fixed. -/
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

inductive BandModel (data : SmoothInitialData M) (σ : HorizonSign)
    (k Δ a μ η ε : ℝ) (H : Set M) : SmoothInitialData M → Set M → Set M → Prop
  | empty (h : supportRegion data σ.factor k H = ∅) :
      BandModel data σ k Δ a μ η ε H data univ ∅
  | tapered {S : Type u} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
      [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [Nonempty S]
      {Y : EmbeddedSurface M S} {X : Y.UnitNormalField data} {T : FaceTube X}
      {R D cap : ℝ} [Fact (-R < R)] {hw : R < T.width} (hD : D ≤ 1)
      (J : TaperedInsertion T σ D η hw k Δ a (μ/4) ε cap H) :
      BandModel data σ k Δ a μ η ε H J.result J.shift.region (closedStrip T.chart R)

structure RealizedBand (data : SmoothInitialData M) (σ : HorizonSign)
    (k Δ a μ η ε : ℝ) (H V : Set M) where
  result : SmoothInitialData M
  region : Set M
  collar : Set M
  retained : Set M
  rim : Set M
  support : Set M
  δ : ℝ
  band : SearchBand data result σ.factor k Δ δ H region collar retained rim
  budget : BudgetBand data result σ.factor k a ε H collar support
  location : support ⊆ V ∩ H
  model : BandModel data σ k Δ a μ η ε H result region support

variable [SigmaCompactSpace M]

theorem ShiftRange.realized (h : ShiftRange data K μ χ) (hh : H ⊆ K)
    (hs : SignedSearch data B σ k μ H) (hk : -χ < k)
    (hf : SmoothSearchFront (supportRegion data σ.factor k H))
    (hη : 0 < η) (ho : IsOpen V) (hv : supportRegion data σ.factor k H ⊆ V) :
    ∃ τ > (0:ℝ), ∀ a Δ ε : ℝ, -k ≤ a → a < -k+τ → 0 < Δ → 0 < ε →
      Nonempty (RealizedBand data σ k Δ a μ η ε H V) := by
  rcases hf with he|⟨hr,S,ts,cs,ms,ks,hs',ns,Y,he⟩
  · refine ⟨1,one_pos,?_⟩
    intro a Δ ε _ _ _ _
    obtain ⟨δ,_,hb⟩ := hs.empty_band he Δ
    exact ⟨⟨data,univ,∅,univ,∅,∅,δ,hb,BudgetBand.empty _ _ _ _ _ _,empty_subset _,.empty he⟩⟩
  have : Fact (-(1:ℝ)<1) := ⟨by norm_num⟩
  have hv' : Set.range Y.map ⊆ V := he.symm.subset.trans
    ((supportRegion_closed _ _ _ _).frontier_subset.trans hv)
  obtain ⟨T,hw,hl,τ,hτ,hj⟩ :=
    h.tapered hh hs hk hr he (R:=1) (D:=1/4) (by norm_num) (by norm_num) hη ho hv'
  refine ⟨τ,hτ,?_⟩
  intro a Δ ε ha ht hΔ hε
  obtain ⟨J⟩ := hj a Δ ε 1 ha ht hΔ hε one_pos
  exact ⟨⟨J.result,J.shift.region,J.shift.collar,J.shift.retained,J.shift.rim,
    closedStrip T.chart 1,J.shift.localData.δ,J.band,J.budget_band,hl,.tapered (by norm_num) J⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
