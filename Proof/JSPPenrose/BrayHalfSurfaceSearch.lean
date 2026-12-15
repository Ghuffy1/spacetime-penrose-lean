import JSPPenrose.BrayHalfSurfacePieces

/-! Stable components of a smooth maximal support region have no nontrivial periods. -/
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
variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S]
    {D : SmoothInitialData M} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {σ : HorizonSign} {k μ : ℝ} {H : Set M} {Y : EmbeddedSurface M S}
    {N : Y.UnitNormalField (D.traceShift σ k)} {θ : S → S → ℝ}

theorem primitive_of_search [PreconnectedSpace S] [Nonempty S]
    (hs : SignedSearch D B σ k μ H) (hf : SearchFace N H) (hθ : LocalPotentials θ) :
    ∃ f : S → ℝ, ∀ p, ∃ a, θ p =ᶠ[𝓝 p] fun y => a + f y := by
  have hd (p : S) : Real.sqrt ((D.traceShift σ k).intrinsicMomentumNormSq (Y.map p)) <
      (D.traceShift σ k).intrinsicEnergyDensity (Y.map p) := by
    have hy := (supportRegion_closed D σ.factor k H).frontier_subset (hf.frontier p)
    exact sub_pos.mp (hs.margin.trans_le (hs.shifted _ (interior_subset (hs.free hy))))
  obtain ⟨e,he,u,hu,hp,hl⟩ := hf.stability hs
  obtain ⟨G,hG⟩ := stable_positive N .future hd hu hp
    (fun p => (mul_nonneg he (hp p).le).trans_eq (hl p).symm)
  obtain ⟨f,_,hf⟩ := hθ.primitive Y G hG
  exact ⟨f,hf⟩

theorem global_primitive_of_search (hs : SignedSearch D B σ k μ H)
    (hf : SearchFace N H) (hθ : LocalPotentials θ) :
    ∃ f : S → ℝ, Continuous f ∧ ∀ p, ∃ a, θ p =ᶠ[𝓝 p] fun y => a + f y := by
  apply hθ.join
  intro p
  let ψ := fun q y : part p => θ q.1 y.1
  have hψ : LocalPotentials ψ := by
    refine ⟨fun q => (hθ.smooth q.1).comp contMDiff_subtype_val,?_⟩
    intro q
    filter_upwards [(continuous_subtype_val.tendsto q).eventually (hθ.overlap q.1)] with x hx
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,(continuous_subtype_val.tendsto x).eventually ha⟩
  exact primitive_of_search hs (hf.restrict (part p)) hψ

end JSPPenrose.BrayHalf.Surf
