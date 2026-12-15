import JSPPenrose.FarFieldIncrement

/-! The physical norm of the momentum change is of smaller order than the positive forcing. -/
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

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

lemma Rate.from_sq {a : E → ℝ} (ha : Rate (r+r) (fun z => a z ^ 2)) : Rate r a := by
  obtain ⟨C,hC,h⟩ := ha.norm_bound
  apply Rate.bound (C:=Real.sqrt C)
  filter_upwards [h,large] with z hz hz'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hC.le,sq (‖z‖ ^ (-r)),← Real.rpow_add (zero_lt_one.trans_le hz'),
    Real.norm_eq_abs,sq_abs]
  simpa only [Real.norm_of_nonneg (sq_nonneg _),neg_add] using hz

lemma Rate.square_root {a : E → ℝ} (ha : Rate (r+r) a) (hn : ∀ z, 0 ≤ a z) :
    Rate r (fun z => Real.sqrt (a z)) := by
  apply Rate.from_sq
  exact ha.congr (Eventually.of_forall fun z => (Real.sq_sqrt (hn z)).symm)

include h in
lemma increment_rate (hd : e.HasRequiredDecay d) :
    Rate (7/2) (fun z => d.covectorNorm (e.chart.symm z) (increment Z d (e.chart.symm z))) := by
  apply Rate.from_sq
  refine Rate.congr ?_ (EventuallyEq.symm (momentum_square h))
  exact Rate.sum Finset.univ fun i => Rate.sum Finset.univ fun j =>
    ((entry (inverse hd) i j).times (momentum_rate hd p i) (s:=7/2) (by norm_num)).mul
      (momentum_rate hd p j)

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
