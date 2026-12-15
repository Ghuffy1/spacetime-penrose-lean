import JSPPenrose.StationaryOutward
import JSPPenrose.StationaryAdjoint
import JSPPenrose.StationaryLapse
import JSPPenrose.StationarySchwarzschild

/-! Proper Schwarzschild realization from the original adjoint, free boundary variations and the outward inequality. -/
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

variable {ν : Y.UnitNormalField d} {a : T → ℝ} {Z : SurfaceVectorField T}
    {η : (T → ℝ) → ℝ}


variable [T2Space X] [T2Space T] [CompactSpace T]

local instance boundaryRealizationMeasurable : MeasurableSpace T := borel T
local instance boundaryRealizationBorel : BorelSpace T := ⟨rfl⟩


local instance originalMeasurable : MeasurableSpace X := borel X
local instance originalBorel : BorelSpace X := ⟨rfl⟩

variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (H : Adjoint R) (B : FreeBoundary R ν σ m η) (O : Outward Y d η a Z)
  (cover : Set.range Y.map = (𝓡∂ 3).boundary X) (hm : 0 < m)
  (A : StationaryEnd e R t v)
  (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * m^2)
include H B O cover hm A area


theorem adjoint_rigidity : ∃ F, Patch.Realizes d m F := by
  obtain ⟨b,hb⟩ := B.adjoint O H.nonnegative
  have hu := H.equations.positive H.nonnegative A.lapse_nonzero
  exact stationary_rigidity H.equations (B.laws fun x => (H.active x).2.1)
    cover hm hu hb A area

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
