import JSPPenrose.SheetBarrierMap

/-! One signed search bounds the corresponding side of the trace whenever the double restricts to the two inserted bands. -/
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

variable [T2Space M] [T2Space N] {V X : Set N}

theorem SheetMap.separate (Q : SheetMap data altered Ω V X) (P : ExhaustionData data)
    (hc : SearchCore base K w μ) (hΔ : 0 < Δ) (hl : -a ≤ b-Δ)
    (h₁ : SearchBand base first s b Δ δ H U C L₁ A)
    (h₂ : SearchBand base second (-s) k Δ δ' H' U' C' L₂ A')
    (hV : V ⊆ U ∩ U') (hi : ∀ z ∈ V, (𝓡∂ 3).IsInteriorPoint z)
    (hx : L₁ ∩ L₂ ⊆ X) (hK : K ∩ X ⊆ H)
    (hm : ∀ z ∈ C, SameNear altered first z) (hm' : ∀ z ∈ C', SameNear altered second z)
    (ht : ∀ z ∈ L₁ ∩ L₂, SameNear altered base z) :
    Nonempty (SeparatedSign data Ω base s a) := by
  have hint : ∀ p ∈ Ω, (𝓡∂ 3).IsInteriorPoint (Q.fold p) :=
    fun p hp => hi _ (Q.image p hp)
  have hv := Q.patch.pull_leaves Q.source Q.fold.continuous Q.agrees
    (fun p hp => (hV (Q.image p hp)).1) hint h₁.leaves hm
  have hv' := Q.patch.pull_leaves Q.source Q.fold.continuous Q.agrees
    (fun p hp => (hV (Q.image p hp)).2) hint h₂.leaves hm'
  refine separation_from_core P (Q.patch.retained base) hc h₁.core h₁.negative.le hΔ
    h₁.enlarged.1.le h₁.enlarged.2.le hl hv hv' (h₂.closed_band.preimage Q.fold.continuous)
    (Q.retained_closed (h₁.closed_retained.inter h₂.closed_retained))
    h₁.closed_rim h₁.subset h₁.expansion (Q.retained_source hx ht) ?_ ?_ ?_
  · intro p hp
    rw [CommonPatch.retained_apply,← Q.agrees p (Q.retained_side hx hp)]
    exact fun hk => hK ⟨hk,hx hp.2⟩
  · intro p hp hL
    rw [CommonPatch.retained_apply,← Q.agrees p hp.1]
    intro hn
    exact Q.retained_near hp.1 (inter_mem (h₁.rim _ hL.2.1 hn)
      (h₂.beyond _ (hV (Q.image p hp.1)).2 hp.2).1)
  intro p hp hn
  obtain ⟨hL,hnot⟩ := h₁.beyond _ (hV (Q.image p hp.1)).1 hn
  have hL' := (h₂.beyond _ (hV (Q.image p hp.1)).2 hp.2).1
  rw [CommonPatch.retained_apply,← Q.agrees p hp.1]
  have hp' : Q.fold p ∈ L₁ ∩ L₂ := mem_of_mem_nhds (inter_mem hL hL')
  exact ⟨⟨subset_closure hp.1,hp'⟩,hnot⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
