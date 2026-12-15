import JSPPenrose.StationaryRealization
import JSPPenrose.NormalizeIdentity
import JSPPenrose.NormalizeFrame

/-! A proper smooth Schwarzschild realization from the adjoint and four physical integral identities, with no end assumptions on the adjoint fields. -/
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

attribute [local instance] boundaryRealizationMeasurable boundaryRealizationBorel
attribute [local instance] originalMeasurable originalBorel
open RestCorrection Normalization
open scoped RealInnerProductSpace
variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (H : Adjoint R) (B : FreeBoundary R ν σ m η) (O : Outward Y d η a Z)
  (cover : Set.range Y.map = (𝓡∂ 3).boundary X) (hm : 0 < m)
  {b : Boost} (hd : e.HasRequiredDecay d) (P : Pairings e R b)
  (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * m^2)
include H B O cover hm hd P area


theorem normalized_rigidity : ∃ F, Patch.Realizes d m F := by
  obtain ⟨p⟩ := ‹Nonempty T›
  have he : Twist.End e d := ⟨hd,Y.map p,e.boundary_subset
    (show Y.map p ∈ (𝓡∂ 3).boundary X from cover ▸ mem_range_self p)⟩
  exact adjoint_rigidity H B O cover hm
    (normalize_integrals he H.equations H.nonnegative P) area

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
