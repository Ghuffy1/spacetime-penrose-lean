import JSPPenrose.BrayHalfFixedLevel

/-! The conformal quadratic form on a reflected manifold carrying an essential
cylinder between two fixed levels has no positive lower bound. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfSpectralObstructionMeas : MeasurableSpace M := borel M
local instance BrayHalfSpectralObstructionBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
open FixedProfileJet FixedProfileJet.ExhaustionData OuterAtlas
variable {R : SheetReflection D}



variable {A C : Set M} {θ : M → M → ℝ} {γ : Rectangle.Plane → M}

theorem spectral_obstruction [CompactSpace M] (h : Surf.Angular θ γ)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ha : MirrorLevel R.map A f) (hc : MirrorLevel R.map C g) (hd : Disjoint A C)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ A) (h₁ : ∀ x : ℝ, γ (x,1) ∈ C) :
    ¬ Positive D := by
  intro hp
  obtain ⟨ψ,hs,hψ,he,hpos⟩ := hp.symmetric hi R
  let J := conformalReflection R hs hψ he
  exact h.obstruction hi (MirrorLevel.minimal (R:=J) ha hi)
    (MirrorLevel.minimal (R:=J) hc hi) hd h₀ h₁ hpos

end JSPPenrose.BrayHalf.Spectrum
