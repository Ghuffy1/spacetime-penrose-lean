import JSPPenrose.BudgetBand

/-! The strict pointwise reserve passes to both closed sheets and supplies the two separated signs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

open Exterior RestCorrection
variable {altered aux : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω L : Set M} {K H A F U C E : Set N}
    {π₀ : M → N}

variable {first second : SmoothInitialData N} {H' A' U' C' E' : Set N}
    {L₁ L₂ : Set N} {δ' : ℝ}
    {J : ConnectedComponents (BoundaryPoint N) → HorizonSign}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap

variable {V X : Set N}

theorem SheetMap.transport_slack (Q : SheetMap data altered Ω V X)
    (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint z) (hm : ∀ z ∈ closure V, TraceSlack altered a z)
    (hp : p ∈ closure Ω) : TraceSlack data a p := by
  have hv : Q.fold p ∈ closure V := by
    apply closure_minimal _ (isClosed_closure.preimage Q.fold.continuous) hp
    exact fun z hz => subset_closure (Q.image z hz)
  obtain ⟨he,ht⟩ := Q.densities hi hp
  unfold TraceSlack
  rw [he,ht]
  exact hm _ hv

theorem SheetMap.trace_budget (Q : SheetMap data altered Ω V X)
    (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint z) (hm : ∀ z ∈ closure V, TraceSlack altered a z)
    {R : SheetReflection data} (ha : 0 < a) (he : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (h : ∀ p, p ∈ closure Ω ∨ R.map p ∈ closure Ω) :
    TraceBudget data a := by
  refine ⟨ha,fun p => ?_⟩
  rcases h p with hp|hp
  · exact Q.transport_slack hi hm hp
  have hh := Q.transport_slack hi hm hp
  unfold TraceSlack at hh
  rw [reflected_margin R p (he p),reflected_trace R p,abs_neg] at hh
  exact hh

variable [T2Space M] [T2Space N] {B B' : Set N} {ε : ℝ}

theorem JoinedOn.strict_sheet_budget
    (h : JoinedOn base first second altered B B')
    (hs : PairedDomains base J b k μ K H H')
    (Q : SheetMap data altered Ω (U ∩ U') (outsideSearches base b k H H'))
    {R : SheetReflection data} {S : ClosedSurface M} {c' : SmoothCoordinateChart M}
    {r₁ r₂ rate : ℝ}
    (hhalf : SmoothHalf R Ω S c) (geom : PreparedHeightGeometry data c c' r₁ r₂ rate)
    (ha : TraceBudget base a)
    (hc : SearchCore base K w μ) (hΔ : 0 < Δ) (hl : -a ≤ b-Δ) (hl' : -a ≤ k-Δ)
    (h₁ : SearchBand base first 1 b Δ δ H U C L₁ A)
    (h₂ : SearchBand base second (-1) k Δ δ' H' U' C' L₂ A')
    (hg : BudgetBand base first 1 b a ε H C B)
    (hg' : BudgetBand base second (-1) k a ε H' C' B') :
    TraceBudget data a ∧
      Nonempty (SeparatedSign data Ω base 1 a) ∧ Nonempty (SeparatedSign data Ω base (-1) a) := by
  have hi : ∀ z ∈ U ∩ U', (𝓡∂ 3).IsInteriorPoint z := by
    intro z hz
    by_cases hv : z ∈ supportRegion base 1 b H
    · exact h₁.attachment z hz.1 hv
    by_cases hx : z ∈ supportRegion base (-1) k H'
    · exact h₂.attachment z hz.2 hx
    exact hs.interior (fun hp => hp.elim hv hx)
  have hv : ∀ z ∈ closure (U ∩ U'), TraceSlack altered a z :=
    fun _ hz => h.slack h₁ h₂ hg hg' ha hz
  have hb := Q.trace_budget hi hv ha.1 geom.interior hhalf.cover
  let P : ExhaustionData data :=
    ⟨c,c',r₁,r₂,rate,geom,1,one_pos,1,one_pos,4,le_rfl,1/8,⟨by norm_num,le_rfl⟩,
      1,one_pos,1,one_pos,0,le_rfl,fun _ => 0,continuous_const,
      fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => rfl⟩

  refine ⟨hb,hs.sheet_separation Q P hc hΔ hl hl' h₁ h₂ ?_ ?_ ?_⟩
  · exact fun p hp => h.left p (hg.control.subset hp)
  · exact fun p hp => h.right p (hg'.control.subset hp)
  · exact fun p hp => h.common (h₁.unchanged p hp.1) (h₂.unchanged p hp.2)

end JSPPenrose.FixedProfileJet.ExhaustionData
