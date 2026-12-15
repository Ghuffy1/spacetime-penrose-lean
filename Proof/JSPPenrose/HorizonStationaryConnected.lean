import JSPPenrose.HorizonSingle
import JSPPenrose.StationarySchwarzschild

/-! A stationary realization has a single boundary component. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

variable [T2Space X] [T2Space T] [CompactSpace T]
    {a b : T → ℝ} {Z : SurfaceVectorField T}
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a Z b)

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩


variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)
include H L cover hm hu h A


variable [NormalSpace X]

theorem stationary_connected
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * m^2) :
    IsPreconnected ((𝓡∂ 3).boundary X) := by
  have S₀ := scalar_end H L cover hm hu h A area
  have hlead : A.Leading hm := ⟨Mean.leading S₀, Mean.gradient S₀ hm⟩
  obtain ⟨P,S,⟨O⟩,ht,hi,he⟩ := construct_static H L cover hm hu h A
  let E := O.endData A hm he hlead
  have D := atlas H L cover hm hu h O hi
  have B : PositiveRegion S R _ m :=
    ⟨O,hm,hu,(fun x => (H.active x).2.1),hi,O.end_limit E he,ht,D.trace O L h⟩
  exact B.horizon_of_end E

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
