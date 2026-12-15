import JSPPenrose.FarFieldMomentumRow

/-! The affine covector change and its squared norm in the physical metric. -/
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

def increment (Z : Dyads X) (d : SmoothInitialData X) (x : X) :=
  (Z.family d 1).momentumCovector x - d.momentumCovector x

include h in
lemma increments :
    ∀ᶠ z in 𝓕, ∀ s, (𝑫 s).momentumCovector (e.chart.symm z) =
      d.momentumCovector (e.chart.symm z) + s • increment Z d (e.chart.symm z) := by
  filter_upwards [momentum_row h,far_target e] with z hz ht s
  apply ContinuousLinearMap.ext
  intro v
  rw [← (e.coordinateBasis ht).sum_repr v]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← e.coordinateVector_eq_basis i ht,add_apply,smul_apply,increment,
    sub_apply,smul_eq_mul,hz]
  ring

include h in
lemma momentum_square :
    ∀ᶠ z in 𝓕, d.covectorNorm (e.chart.symm z) (increment Z d (e.chart.symm z)) ^ 2 =
      ∑ i, ∑ j, (𝒈 z)⁻¹ i j * tensorDivergence 𝒈 (polar p) z i *
        tensorDivergence 𝒈 (polar p) z j := by
  filter_upwards [momentum_row h,far_target e] with z hz ht
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  change ‖increment Z d (e.chart.symm z)‖ ^ 2 = _
  rw [MetricContraction.dualNormSq_eq_inverse_gram (e.coordinateBasis ht),
    e.gram_coordinateBasis d ht]
  simp only [← e.coordinateVector_eq_basis _ ht,increment,sub_apply,hz,one_mul,add_sub_cancel_left]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
