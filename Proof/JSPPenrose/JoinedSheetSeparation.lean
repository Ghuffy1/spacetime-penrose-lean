import JSPPenrose.PairedLocalJoin
import JSPPenrose.SheetMixedSeparation

/-! Both separation conditions for the locally joined fields. The double may use the component of the sheet reaching the end. -/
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

variable [T2Space M] [T2Space N] {B B' : Set N} {ε : ℝ}

theorem JoinedOn.sheet_separation
    (h : JoinedOn base first second altered B B')
    (hs : PairedDomains base J b k μ K H H')
    (Q : SheetMap data altered Ω (U ∩ U') (outsideSearches base b k H H'))
    (P : ExhaustionData data)
    (hc : SearchCore base K w μ) (hΔ : 0 < Δ) (hl : -a ≤ b-Δ) (hl' : -a ≤ k-Δ)
    (h₁ : SearchBand base first 1 b Δ δ H U C L₁ A)
    (h₂ : SearchBand base second (-1) k Δ δ' H' U' C' L₂ A')
    (hg : BandControl base first 1 b a ε H C B)
    (hg' : BandControl base second (-1) k a ε H' C' B') :
    Nonempty (SeparatedSign data Ω base 1 a) ∧ Nonempty (SeparatedSign data Ω base (-1) a) :=
  hs.sheet_separation Q P hc hΔ hl hl' h₁ h₂
    (fun p hp => h.left p (hg.subset hp)) (fun p hp => h.right p (hg'.subset hp))
    (fun p hp => h.common (h₁.unchanged p hp.1) (h₂.unchanged p hp.2))

end JSPPenrose.FixedProfileJet.ExhaustionData
