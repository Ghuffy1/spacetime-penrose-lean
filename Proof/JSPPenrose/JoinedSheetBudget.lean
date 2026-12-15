import JSPPenrose.SheetBudgetTransport
import JSPPenrose.PreparedCollarComparison

/-! The two bands supply the trace and support hypotheses for the deformation on an isometric reflective double. -/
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
variable [T2Space M] [T2Space N] {B B' : Set N} {ε : ℝ}

theorem JoinedOn.sheet_budget
    (h : JoinedOn base first second altered B B')
    (hs : PairedDomains base J b k μ K H H')
    (Q : SheetMap data altered Ω (U ∩ U') (outsideSearches base b k H H'))
    {R : SheetReflection data} {S : ClosedSurface M} {c' : SmoothCoordinateChart M}
    {r₁ r₂ rate : ℝ}
    (hhalf : SmoothHalf R Ω S c) (geom : PreparedHeightGeometry data c c' r₁ r₂ rate)
    (hm : ∀ z, 0 < constraintMargin base z) (ha : TraceAllowance base a)
    (hc : SearchCore base K w μ) (hΔ : 0 < Δ) (hl : -a ≤ b-Δ) (hl' : -a ≤ k-Δ)
    (h₁ : SearchBand base first 1 b Δ δ H U C L₁ A)
    (h₂ : SearchBand base second (-1) k Δ δ' H' U' C' L₂ A')
    (hg : BandControl base first 1 b a ε H C B)
    (hg' : BandControl base second (-1) k a ε H' C' B') :
    (∀ p, 0 < constraintMargin data p) ∧ TraceAllowance data a ∧
      Nonempty (SeparatedSign data Ω base 1 a) ∧ Nonempty (SeparatedSign data Ω base (-1) a) := by
  have hi : ∀ z ∈ U ∩ U', (𝓡∂ 3).IsInteriorPoint z := by
    intro z hz
    by_cases hv : z ∈ supportRegion base 1 b H
    · exact h₁.attachment z hz.1 hv
    by_cases hx : z ∈ supportRegion base (-1) k H'
    · exact h₂.attachment z hz.2 hx
    exact hs.interior (fun hp => hp.elim hv hx)
  have hv : ∀ z ∈ closure (U ∩ U'), MarginTrace altered a z :=
    fun _ hz => h.margin h₁ h₂ hg hg' (fun q => ⟨hm q,ha.2 q⟩) hz
  have hb := Q.budget hi hv ha.1 geom.interior hhalf.cover
  let P : ExhaustionData data :=
    ⟨c,c',r₁,r₂,rate,geom,1,one_pos,1,one_pos,4,le_rfl,1/8,⟨by norm_num,le_rfl⟩,
      1,one_pos,1,one_pos,0,le_rfl,fun _ => 0,continuous_const,
      fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => rfl⟩
  exact ⟨hb.1,hb.2,h.sheet_separation hs Q P hc hΔ hl hl' h₁ h₂ hg hg'⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
