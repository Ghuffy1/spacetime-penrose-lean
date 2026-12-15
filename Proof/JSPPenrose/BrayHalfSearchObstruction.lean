import JSPPenrose.BrayHalfSurfaceSearch
import JSPPenrose.BrayHalfCylinder

/-! A cylinder with a nontrivial angular period cannot cross a smooth maximal search region. -/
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


structure Angular (θ : M → M → ℝ) (γ : Rectangle.Plane → M) : Prop where
  smooth : ∀ p, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (θ p)
  overlap : ∀ p, ∀ᶠ x in 𝓝 p, ∃ a, θ p =ᶠ[𝓝 x] fun y => a + θ x y
  continuous : Continuous γ
  period : ∀ p, ∃ a, ∀ᶠ y in 𝓝 p, θ (γ p) (γ y) = a + y.1

theorem Angular.pullback (h : Angular θ γ) (Y : EmbeddedSurface M S) :
    LocalPotentials (fun p q => θ (Y.map p) (Y.map q)) := by
  refine ⟨fun p => (h.smooth _).comp Y.smoothEmbedding.contMDiff,?_⟩
  intro p
  have hc := Y.smoothEmbedding.contMDiff.continuous
  filter_upwards [(hc.tendsto p).eventually (h.overlap (Y.map p))] with q hq
  obtain ⟨a,ha⟩ := hq
  exact ⟨a,(hc.tendsto q).eventually ha⟩

theorem Angular.no_search [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S]
    (h : Angular θ γ) (hs : SignedSearch D B σ k μ H)
    (hr : closure (interior (supportRegion D σ.factor k H)) = supportRegion D σ.factor k H)
    (hy : frontier (supportRegion D σ.factor k H) = range Y.map)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ supportRegion D σ.factor k H)
    (h₁ : ∀ x : ℝ, γ (x,1) ∉ supportRegion D σ.factor k H) : False := by
  classical
  obtain ⟨f,hf,he⟩ := global_primitive_of_search hs (hs.face hr hy) (h.pullback Y)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let F := Function.extend Y.map f (fun _ => 0)
  have hF (x : S) : F (Y.map x) = f x := Y.smoothEmbedding.isEmbedding.injective.extend_apply _ _ _
  apply Rectangle.no_bounded_lift (F := F) (C := C) (supportRegion_closed _ _ _ _) h.continuous h₀ h₁
  · rw [hy]
    rintro _ ⟨x,rfl⟩
    rw [hF,← Real.norm_eq_abs]
    exact hC x (mem_univ x)
  rw [hy]
  rintro p ⟨x,hx⟩
  obtain ⟨a,ha⟩ := he x
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (Y.smoothEmbedding.isEmbedding.isInducing.image_mem_nhdsWithin ha)
  rw [hx] at hu
  obtain ⟨b,hb⟩ := h.period p
  filter_upwards [(h.continuous.tendsto p).eventually hu,hb] with y huy hby
  intro hy
  obtain ⟨z,hz,hzy⟩ := hU ⟨huy,hy⟩
  change θ (Y.map x) (Y.map z) = a + f z at hz
  have hz' : θ (Y.map x) (Y.map x) = a + f x := ha.self_of_nhds
  have hx' := hb.self_of_nhds
  rw [← hx,← hzy] at hby
  rw [← hx] at hx'
  rw [← hx,← hzy,hF,hF]
  linarith only [hby,hx',hz,hz']

end JSPPenrose.BrayHalf.Surf
