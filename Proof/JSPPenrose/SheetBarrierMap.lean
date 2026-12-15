import JSPPenrose.CommonPatchRetained
import JSPPenrose.SearchEmptyBand

/-! The fold need only preserve the data on the open sheet. Continuity on its closure controls the retained comparison set. -/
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

structure SheetMap (data : SmoothInitialData M) (altered : SmoothInitialData N)
    (Ω : Set M) (V X : Set N) where
  patch : CommonPatch data altered
  fold : ContinuousMap M N
  source : Ω ⊆ patch.map.source
  open_side : IsOpen Ω
  agrees : ∀ p ∈ Ω, fold p = patch.map p
  image : ∀ p ∈ Ω, fold p ∈ V
  away : ∀ p ∈ closure Ω, fold p ∈ X → p ∈ Ω

variable {V X : Set N} (Q : SheetMap data altered Ω V X)

def SheetMap.retained (R : Set N) : Set M := closure Ω ∩ Q.fold ⁻¹' R

theorem SheetMap.retained_closed (hr : IsClosed A) : IsClosed (Q.retained A) :=
  isClosed_closure.inter (hr.preimage Q.fold.continuous)

theorem SheetMap.retained_near (hp : p ∈ Ω) (h : A ∈ 𝓝 (Q.fold p)) :
    Q.retained A ∈ 𝓝 p :=
  inter_mem (mem_of_superset (Q.open_side.mem_nhds hp) subset_closure)
    (Q.fold.continuous.continuousAt.preimage_mem_nhds h)

theorem SheetMap.retained_side (ha : A ⊆ X) (hp : p ∈ Q.retained A) : p ∈ Ω :=
  Q.away p hp.1 (ha hp.2)

theorem SheetMap.retained_source (ha : A ⊆ X) (h : ∀ z ∈ A, SameNear altered base z) :
    Q.retained A ⊆ (Q.patch.retained base).map.source := by
  intro p hp
  have ht := Q.retained_side ha hp
  apply Q.patch.mem_retained (Q.source ht)
  rw [← Q.agrees p ht]
  exact h _ hp.2

end JSPPenrose.FixedProfileJet.ExhaustionData
