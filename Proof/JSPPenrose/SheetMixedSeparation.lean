import JSPPenrose.SheetSignSeparation

/-! For the two original searches the open sheet avoids the opposite region on each retained set. Both signed obstructions follow with the same trace allowance. -/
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

variable [T2Space M] [T2Space N]

theorem PairedDomains.sheet_separation
    (h : PairedDomains base J b k μ K H H')
    (Q : SheetMap data altered Ω (U ∩ U') (outsideSearches base b k H H'))
    (P : ExhaustionData data)
    (hc : SearchCore base K w μ) (hΔ : 0 < Δ) (hl : -a ≤ b-Δ) (hl' : -a ≤ k-Δ)
    (h₁ : SearchBand base first 1 b Δ δ H U C L₁ A)
    (h₂ : SearchBand base second (-1) k Δ δ' H' U' C' L₂ A')
    (hm : ∀ z ∈ C, SameNear altered first z) (hm' : ∀ z ∈ C', SameNear altered second z)
    (ht : ∀ z ∈ L₁ ∩ L₂, SameNear altered base z) :
    Nonempty (SeparatedSign data Ω base 1 a) ∧ Nonempty (SeparatedSign data Ω base (-1) a) := by
  have hi : ∀ z ∈ U ∩ U', (𝓡∂ 3).IsInteriorPoint z := by
    intro z hz
    by_cases hv : z ∈ supportRegion base 1 b H
    · exact h₁.attachment z hz.1 hv
    by_cases hx : z ∈ supportRegion base (-1) k H'
    · exact h₂.attachment z hz.2 hx
    exact h.interior (fun hp => hp.elim hv hx)
  have hx : L₁ ∩ L₂ ⊆ outsideSearches base b k H H' :=
    fun _ hp he => he.elim (h₁.exterior hp.1) (h₂.exterior hp.2)
  have hs : SearchBand base first (-(-1)) b Δ δ H U C L₁ A := by rw [neg_neg]; exact h₁
  exact ⟨Q.separate P hc hΔ hl h₁ h₂ (Subset.refl _) hi hx
      (h.retained.trans inter_subset_left) hm hm' ht,
    Q.separate P hc hΔ hl' h₂ hs (fun _ hp => ⟨hp.2,hp.1⟩) hi
      (fun _ hp => hx ⟨hp.2,hp.1⟩) (h.retained.trans inter_subset_right)
      hm' hm (fun z hp => ht z ⟨hp.2,hp.1⟩)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
