import JSPPenrose.BrayHalfTorus
import JSPPenrose.AMOuterRegularity

/-! An essential cylinder between disjoint minimal levels obstructs positive scalar curvature. -/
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


theorem Angular.obstruction [T2Space M] [CompactSpace M] {g : M → ℝ} (h : Angular θ γ)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (ha : MinimalLevel D A f) (hc : MinimalLevel D C g) (hd : Disjoint A C)
    (h₀ : ∀ x : ℝ, γ (x,0) ∈ A) (h₁ : ∀ x : ℝ, γ (x,1) ∈ C) :
    ¬ ∀ p, 0 < D.scalarCurvature p := by
  intro hp
  obtain ⟨_,_,_,_,_,hr,hf,hn⟩ := h.forces_nonsmooth hi hp ha hc hd h₀ h₁
  exact hn (hr.sheet hf)

end JSPPenrose.BrayHalf.Surf
