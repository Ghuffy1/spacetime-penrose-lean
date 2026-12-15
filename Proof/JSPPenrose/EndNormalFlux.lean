import JSPPenrose.EndCoordinateFlux
import JSPPenrose.EndBoostedFlux

/-! In the adapted Euclidean coordinates, compact tests recover the prescribed mass. -/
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


variable [ConnectedSpace X]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)



local notation "E" => SpatialPoint
local notation "J" => axesMap (stationaryBoost A hm)


def NormalFlux (V : E → E) (m : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (g : E → ℝ) (c : ℝ), FlatTest g r c →
    (∫ y, fderiv ℝ g y (V y)) = -(4 * Real.pi * m) * c

def StationaryEnd.outflow : E → E := densityPush J t (rawFlux e R)

include H L cover hu h in
theorem normal_flux
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * m^2) :
    NormalFlux (A.outflow hm) m := by
  obtain ⟨r,D⟩ := (plateau_large e A.decay A.norm_limit).exists
  have hr := D.positive
  refine ⟨reserve J r,by unfold reserve; positivity,?_⟩
  intro g c hg
  have hk := hg.pre J
  have hx := komar H L cover hm hu h area e (hk.reg D) (hk.support A.toEnd)
    (fun _ hz => hk.boundary D hz)
  rw [StationaryEnd.outflow,densityPush_integral J A.time (axesMap_det (stationaryBoost A hm))
    hg.smooth,← hk.formula D]
  exact hx.2

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
