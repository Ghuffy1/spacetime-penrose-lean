import JSPPenrose.BrayNullOrbitMap
import JSPPenrose.BrayNullLarge

/-! A closed coframe asymptotic to the standard Cartesian coframe gives global
Euclidean coordinates, with no assumption on the fundamental group. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

theorem global_coordinates [T2Space X] [ConnectedSpace X]
    {e : AsymptoticEnd X} {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
    (A : End e d) (hi : ∀ x : X, (𝓡∂ 3).IsInteriorPoint x)
    (hα : NullAtlas.Closed e α) :
    ∃ p : X ≃ₘ⟮𝓡∂ 3, 𝓘(ℝ,SpatialPoint)⟯ SpatialPoint,
      ∀ x, mfderiv (𝓡∂ 3) 𝓘(ℝ,SpatialPoint) p x = α x := by
  obtain ⟨r,hr,hs⟩ := NullAtlas.uniform A hα hi
  have H : NullAtlas.Access α r := ⟨hr,hs⟩
  have h : NullAtlas.Wide α := fun _ hu => NullAtlas.arbitrarily_large A hα hu
  obtain ⟨p,_⟩ := A.core
  exact ⟨H.coordinates h p,H.differential h p⟩

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

