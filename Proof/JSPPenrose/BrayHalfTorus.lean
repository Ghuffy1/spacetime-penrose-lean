import JSPPenrose.BrayHalfTwoMinimal
import JSPPenrose.AMOuterRoom

/-! A positive-scalar geometry with two minimal levels and an essential crossing
period would have a nonsmooth separator at a free support level. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open FixedProfileJet FixedProfileJet.ExhaustionData TopologicalSpace
variable {D : SmoothInitialData M} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {σ : HorizonSign} {k μ : ℝ} {H : Set M} {Y : EmbeddedSurface M S}
    {N : Y.UnitNormalField (D.traceShift σ k)} {θ : M → M → ℝ} {γ : Rectangle.Plane → M}

variable {u f : M → ℝ} {p : M} {A C W K L : Set M} {t δ ε : ℝ}
open SmoothInitialData


variable [T2Space M] [CompactSpace M] {g : M → ℝ}
open AMOuter SmoothWindow

theorem Angular.no_sheet {b : ℝ}
    (h : Angular θ γ) (hs : SearchInterval D B σ μ b H) (hk : -b < k) (hn : k < 0)
    (hf : FreeLevel D σ.factor k)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ supportRegion D σ.factor k H)
    (h₁ : ∀ x : ℝ, γ (x,1) ∉ supportRegion D σ.factor k H) :
    ¬ SingleSheet (supportRegion D σ.factor k H) := by
  intro hS
  obtain ⟨f,hf',he,_⟩ := cut_of_sheet hs hk hn hf hS
  let T := RegularLevelSurface.closedSurface f hf'.smooth hf'.interior hf'.regular hf'.zero_compact
  have ht : frontier (supportRegion D σ.factor k H) = range T.embedded.map := by
    rw [← he]
    exact (hf'.front D).1.trans T.range_embedded.symm
  exact h.no_search (hs _ hk.le hn) (regular_closed hs hk hn hf) ht h₀ h₁

theorem Angular.forces_nonsmooth (h : Angular θ γ)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hp : ∀ p, 0 < D.scalarCurvature p)
    (ha : MinimalLevel D A f) (hc : MinimalLevel D C g) (hd : Disjoint A C)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ A) (h₁ : ∀ x : ℝ, γ (x,1) ∈ C) :
    ∃ G : SmoothInitialData M, ∃ k l : ℝ, ∃ H O : Set M, Room G 1 l k ∅ O H ∧
      FreeLevel G 1 k ∧ ¬ SingleSheet (supportRegion G 1 k H) := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨G,b,hb,μ,H,hs,hm,hn⟩ := search_of_minimal hi hp ha hc hd (fun _ => .future)
  obtain ⟨d,⟨hd₀,hdb⟩,hf⟩ := common_level G hb
  have hk := neg_lt_neg hdb
  have ht := neg_neg_of_pos hd₀
  have hs' := hs _ hk.le ht
  obtain ⟨O,ho,hw,hf'⟩ := exists_compact_between hs'.compact_region isOpen_interior hs'.free
  refine ⟨G,-d,-b,H,O,⟨hk,isCompact_empty,ho,empty_subset _,hw,hf',fun x _ => hi x⟩,
    hf .future,?_⟩
  apply h.no_sheet hs hk ht (hf .future) (fun x => hm _ hk.le (h₀ x))
  intro x hx
  exact Set.disjoint_left.mp hn (h₁ x) (interior_subset (hs'.free hx))

end JSPPenrose.BrayHalf.Surf
