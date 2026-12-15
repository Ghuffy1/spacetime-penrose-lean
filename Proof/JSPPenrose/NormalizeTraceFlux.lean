import JSPPenrose.NormalizeTrace
import JSPPenrose.NormalizeCoulombCharge

/-! Exact trace-reversed momentum in the original ADM sphere integral. -/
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


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {U W : SpatialVectorField X} {p₀ : X}
local notation "I₃" => SpatialIndex


local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
variable {s : ℝ}

namespace Dyads
variable {A : Dyads X}

omit [T2Space X] in
lemma reversed_row (A : Dyads X) (d : SmoothInitialData X) (s : ℝ) (hz : z ∈ e.chart.target)
    (i j : I₃) :
    e.tensorInCoordinates (A.family d s) z i j -
      JSPPenrose.tensorTrace (e.metricInCoordinates (A.family d s))
      (e.tensorInCoordinates (A.family d s)) z * e.metricInCoordinates (A.family d s) z i j =
    e.tensorInCoordinates d z i j - JSPPenrose.tensorTrace (e.metricInCoordinates d) (e.tensorInCoordinates d) z * e.metricInCoordinates d z i j + s * A.formAt d (e.chart.symm z)
      (𝐶.inverseDifferential z (spatialDirection i)) (𝐶.inverseDifferential z (spatialDirection j)) := by
  have he (D₀ : SmoothInitialData X) :
      JSPPenrose.tensorTrace (e.metricInCoordinates D₀) (e.tensorInCoordinates D₀) z =
      D₀.intrinsicTrace D₀.secondFundamentalForm (e.chart.symm z) := by
    rw [e.intrinsicTrace_eq_coordinates _ _ hz,e.tensorComponents_secondFundamentalForm]
  rw [he,he,A.trace_family,← stressForm_value]
  let w := e.chart.symm z
  let u := 𝐶.inverseDifferential z (spatialDirection i)
  let v := 𝐶.inverseDifferential z (spatialDirection j)
  change (d.secondFundamentalForm w u v + s * (A.stressForm d w u v -
    d.intrinsicTrace (A.stressForm d) w / 2 * d.metric.inner w u v)) -
    (d.intrinsicTrace d.secondFundamentalForm w - s * (d.intrinsicTrace (A.stressForm d) w / 2)) *
      d.metric.inner w u v =
    d.secondFundamentalForm w u v - d.intrinsicTrace d.secondFundamentalForm w *
      d.metric.inner w u v + s * A.stressForm d w u v
  ring

omit [T2Space X] in
lemma row_diff (h : Matches e d A p) (s : ℝ) (i : I₃) :
    ∀ᶠ z in 𝓕, ‖z‖ ^ 2 * (momentumFluxIntegrand (e.metricInCoordinates (A.family d s))
      (e.tensorInCoordinates (A.family d s)) i z - momentumFluxIntegrand 𝒈 𝒌 i z) = s * p i := by
  filter_upwards [far_target e,h,tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)]
    with z hz hh hl
  rw [← radial_momentum p i hl,mul_left_comm s]
  simp only [momentumFluxIntegrand,radialStress,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [reversed_row A d s hz i j,hh]
  ring

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
