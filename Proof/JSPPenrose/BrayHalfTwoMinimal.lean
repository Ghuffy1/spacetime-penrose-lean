import JSPPenrose.BrayHalfWallSearch

/-! Positive scalar curvature supplies the strict DEC margin needed by the search. -/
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

theorem search_of_minimal (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hp : ∀ p, 0 < D.scalarCurvature p)
    (ha : MinimalLevel D A f) (hc : MinimalLevel D C g) (hd : Disjoint A C)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) :
    ∃ G : SmoothInitialData M, ∃ b > (0:ℝ), ∃ μ, ∃ H : Set M,
      SearchInterval G B .future μ b H ∧
      (∀ t, -b ≤ t → A ⊆ supportRegion G HorizonSign.future.factor t H) ∧ Disjoint C H := by
  obtain ⟨u,hu,h₀,h₁⟩ := split_trace ha.compact hc.compact hd
  obtain ⟨ε,hε,he⟩ := small_tensor (trace_data D hu) hp
  obtain ⟨K,hK,hK₁,hK₂,hK₃⟩ := ha.thin hi isOpen_interior h₀ (half_pos hε)
  obtain ⟨L,hL,hL₁,hL₂,hL₃⟩ := hc.thin hi isOpen_interior h₁ (half_pos hε)
  have hk (p) (hx : p ∈ K) : u p = 1 := interior_subset (hK₂ hx)
  have hl (p) (hx : p ∈ L) : u p = -1 := interior_subset (hL₂ hx)
  have hdis : Disjoint K L := Set.disjoint_left.mpr fun p ha hc => by
    linarith only [hk p ha,hl p hc]
  have hK₄ := hK₃.wall hi hu hK HorizonSign.future.factor
    (fun p hx => by rw [hk p hx]; norm_num [HorizonSign.factor]) ε
  have hL₄ := hL₃.wall hi hu hL (-HorizonSign.future.factor)
    (fun p hx => by rw [hl p hx]; norm_num [HorizonSign.factor]) ε
  rw [show ε / 2 - ε = -(ε/2) by ring] at hK₄ hL₄
  obtain ⟨b,hb,μ,H,hs,hm,hn⟩ := search_of_walls hi hK hL hdis hK₄ hL₄ (half_pos hε) he B
  exact ⟨_,b,hb,μ,H,hs,fun t ht => hK₁.trans (interior_subset.trans (hm t ht)),hn.mono_left hL₁⟩

end JSPPenrose.BrayHalf.Surf
