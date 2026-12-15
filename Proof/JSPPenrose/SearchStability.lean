import JSPPenrose.SearchNoNegative
import JSPPenrose.SearchSurface
import JSPPenrose.SurfacePrincipalEigenfunction

/-! Stability on each connected compact smooth component of the free boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

variable [T2Space M] [SigmaCompactSpace M] [T2Space S] [CompactSpace S] [Nonempty S]
  [PreconnectedSpace S]

theorem SearchFace.stability (h : SearchFace N H) (hs : SignedSearch data B σ k μ H) :
    ∃ eig : ℝ, 0 ≤ eig ∧ ∃ u : C(S, ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ z, 0 < u z) ∧
      ∀ z, Y.surfaceDriftOperator (data.traceShift σ k)
        (N.stabilityPotential .future) (N.signedStabilityDrift .future) u z = eig * u z := by
  obtain ⟨eig,u,hu,hp,he⟩ :=
    SurfaceEnergy.exists_smooth_positive_surface_drift_eigenfunction Y (data.traceShift σ k)
      (N.stabilityPotential .future) (N.stabilityPotential_smooth .future)
      (N.signedStabilityDrift .future) (N.signedStabilityDrift_smooth .future)
  refine ⟨eig,?_,u,hu,hp,he⟩
  by_contra! hneg
  exact h.no_negative hs u hu hp fun z =>
    (he z).trans_lt (mul_neg_of_neg_of_pos hneg (hp z))

end JSPPenrose.FixedProfileJet.ExhaustionData
