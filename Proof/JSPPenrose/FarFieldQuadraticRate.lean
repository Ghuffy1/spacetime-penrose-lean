import JSPPenrose.FarFieldQuadratic

/-! Decay rates for mixed tensor contractions and the trace-adjusted increment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

variable {Q R : TensorField}

lemma trace_rate (hd : e.HasRequiredDecay d) (hQ : Rate r Q) :
    Rate r (JSPPenrose.tensorTrace 𝒈 Q) :=
  Rate.sum Finset.univ fun i => Rate.sum Finset.univ fun j =>
    (entry (inverse hd) i j).times (entry hQ i j) (by ring)

lemma cross_rate (hd : e.HasRequiredDecay d) (hQ : Rate r Q) (hR : Rate t R) :
    Rate (r+t) (cross 𝒈 Q R) :=
  Rate.sum Finset.univ fun i => Rate.sum Finset.univ fun j =>
    Rate.sum Finset.univ fun m => Rate.sum Finset.univ fun n =>
      (((entry (inverse hd) i m).mul (entry (inverse hd) j n)).times
        (entry hQ i j) (s:=r) (by ring)).mul (entry hR m n)

lemma part_rate (hd : e.HasRequiredDecay d) (hQ : Rate r Q) (hR : Rate t R) :
    Rate (r+t) (energyPart 𝒈 Q R) :=
  ((trace_rate hd hQ).mul (trace_rate hd hR)).sub (cross_rate hd hQ hR)

lemma shift_rate (hd : e.HasRequiredDecay d) (p : E) :
    Rate 2 (shiftTensor 𝒈 p) :=
  Rate.value ((tensorDecay_iff_derivativeDecay _ _ _).mp (fall_change hd p).bound)

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
