import JSPPenrose.AMRoundInverse

/-! The angular projection of a positive-mass Schwarzschild realization is locally a smooth diffeomorphism on the original horizon. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace Classical

local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "V" => SpatialPoint
local notation "W" => SurfacePoint
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "δ" => mvfderiv (I:=𝓡 2)
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {A : X → Kruskal.Space} {m : ℝ}

namespace Realizes

/-- No a priori connectedness of the horizon is needed for the local assertion.
Both surfaces use their ordinary smooth structures. -/
theorem angular_local (h : Realizes d m A) :
    IsLocalDiffeomorph I₂ I₂ ∞ h.angular :=
  surface_local_diffeomorph h.angular_smooth h.angular_injective

/-- Transport the boundary metric identity to any global diffeomorphism
whose underlying map is the angular projection. -/
theorem angular_diffeomorph_metric (h : Realizes d m A)
    (e : BoundaryPoint X ≃ₘ⟮𝓡 2, 𝓡 2⟯ SpatialUnitSphere)
    (he : (e : BoundaryPoint X → SpatialUnitSphere) = h.angular)
    (p : BoundaryPoint X) (v w : TangentSpace I₂ p) :
    d.metric.inner p.val
      (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p v)
      (mfderiv I₂ I₃ (Subtype.val : BoundaryPoint X → X) p w) =
    (2*m)^2 * inner ℝ
      (δ (fun q : BoundaryPoint X => (e q).val) p v)
      (δ (fun q : BoundaryPoint X => (e q).val) p w) := by
  rw [he]
  exact h.angular_metric p v w

end Realizes

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
