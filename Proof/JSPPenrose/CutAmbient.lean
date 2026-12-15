import JSPPenrose.CutPlane
import JSPPenrose.CutEndArea
import JSPPenrose.EmbeddedSurfaceArea

/-! Transfer from the induced area integral to the ambient surface measure with the specified normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (Y : EmbeddedSurface X S)
    (d D : SmoothInitialData X) (p : S)
local notation "𝕀" => Fin 2
local notation "𝓣" => trivializationAt SurfacePoint (SurfaceTangent : S → Type _)
local notation "𝑒" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {A : Operator X} {L : Operator X} {r : ℝ}
local notation "𝕏" => Y.map p
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑉" => vec Y d p

variable [CompactSpace S]
open EmbeddedSurface

lemma map_area :
    Measure.map Y.map (Y.inducedAreaMeasure d) =
      d.surfaceAreaMeasure.restrict (Set.range Y.map) := by
  let : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact SurfacePoint S
  have hm : MeasurableSet (Set.range Y.map) := Y.compact_range.isClosed.measurableSet
  have he := Y.smoothEmbedding.isEmbedding.measurableEmbedding hm
  ext K hk
  rw [Measure.map_apply he.measurable hk,Measure.restrict_apply hk,
    ← Y.surfaceAreaMeasure_image_eq_induced d hm (he.measurable hk)
      (HereditarilyLindelofSpace.isLindelof _),Set.image_preimage_eq_inter_range]

lemma ambient_integral (f : X → ℝ) :
    (∫ x in Set.range Y.map, f x ∂d.surfaceAreaMeasure) =
      ∫ z, f (Y.map z) ∂Y.inducedAreaMeasure d := by
  have hm : MeasurableSet (Set.range Y.map) := Y.compact_range.isClosed.measurableSet
  rw [← map_area Y d]
  exact (Y.smoothEmbedding.isEmbedding.measurableEmbedding hm).integral_map f

variable (C : ClosedSurface X) (ν : C.embedded.UnitNormalField d)

lemma closed_integral (f : X → ℝ) :
    (∫ x in C.carrier, f x ∂d.surfaceAreaMeasure) =
      ∫ z : C.carrier, f z.val ∂C.embedded.inducedAreaMeasure d := by
  have h := ambient_integral C.embedded d f
  rw [C.range_embedded] at h
  exact h

def planeTrace (x : X) :=
  d.intrinsicTrace d.secondFundamentalForm x -
    d.secondFundamentalForm x (d.surfaceNormalExtension C ν x) (d.surfaceNormalExtension C ν x)

lemma cut_half (f : X → ℝ) :
    cutFirst d (Dust.halfMetric d f) C =
      ∫ x in C.carrier, f x * planeTrace d C ν x ∂d.surfaceAreaMeasure := by
  rw [closed_integral d C,cutFirst,first]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [tangent_half C.embedded d z ν,planeTrace,surfaceNormalExtension,dite_eq_left z.property]
  rfl

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
