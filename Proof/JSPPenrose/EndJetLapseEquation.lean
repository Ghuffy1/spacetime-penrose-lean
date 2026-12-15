import JSPPenrose.EndJetLapseSource
import JSPPenrose.CoordinateLaplacian
import JSPPenrose.LocalCoordinateMomentum

/-! The coordinate lapse equation with its full nonvacuum term, on the asymptotic coordinate basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

open AsymptoticEnd Matrix
open scoped Matrix.Norms.Elementwise
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}

local notation "B" => Develop.Form SpatialPoint
variable {c : SmoothCoordinateChart X}
open SmoothInitialData


local notation "I₃" => SpatialIndex


local notation "𝑔" => e.metricInCoordinates d
local notation "𝑘" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑈" => pairField e.toSmoothCoordinateChart R

local notation "s₃" => spatialDirection
local notation "G₀" => e.toSmoothCoordinateChart.metricInCoordinates d
local notation "K₀" => e.toSmoothCoordinateChart.tensorInCoordinates d
local notation "x₀" => e.toSmoothCoordinateChart.chart.symm z
local notation "I₀" => e.toSmoothCoordinateChart.inverseDifferential z

lemma bulk_value (hz : z ∈ e.chart.target) (i j : I₃) :
    d.ricciValue x₀ (I₀ (s₃ i)) (I₀ (s₃ j)) +
    Twist.tau d x₀ * d.secondFundamentalForm x₀ (I₀ (s₃ i)) (I₀ (s₃ j)) -
    2 * d.secondFundamentalForm x₀ (Twist.shape d x₀ (I₀ (s₃ i))) (I₀ (s₃ j)) =
    bulk e d i j z := by
  have hr := 𝐶.ricciTensor_eq_coordinates d i j hz
  rw [𝐶.coordinateVector_in_chart i hz,𝐶.coordinateVector_in_chart j hz,d.ricciTensor_apply] at hr
  rw [hr,Twist.tau,𝐶.intrinsicTrace_eq_coordinates d d.secondFundamentalForm hz,
    𝐶.tensorComponents_secondFundamentalForm d,bulk,tensor_at,tensor_at,raised_at d hz]
  rfl

lemma term_value (hz : z ∈ e.chart.target) (i j : I₃) :
    d.metric.inner x₀ (R.Y x₀) (I₀ (s₃ i)) * d.momentumCovector x₀ (I₀ (s₃ j)) =
    currentTerm e R i j z := by
  have hr := 𝐶.momentumCovector_eq_coordinates d j hz
  rw [𝐶.coordinateVector_in_chart j hz] at hr
  rw [hr,currentTerm,currentMetric,form_at,𝐶.inverseDifferential_vectorInCoordinates _ hz]
  rfl

lemma coordinate_equation (H : Twist.Equations R) (hz : z ∈ e.chart.target) (i j : I₃) :
    coordinateHessian 𝑔 (R.u ∘ e.chart.symm) z i j = forceTerm e R i j z := by
  have h := H.second x₀ (I₀ (s₃ i)) (I₀ (s₃ j))
  rw [bulk_value hz,term_value hz,term_value hz] at h
  have hh := 𝐶.hessianTensor_eq_coordinates d R.u R.lapse i j hz
  rw [𝐶.coordinateVector_in_chart i hz,𝐶.coordinateVector_in_chart j hz] at hh
  change d.hessianTensor R.u x₀ (I₀ (s₃ i)) (I₀ (s₃ j)) =
    coordinateHessian 𝑔 (R.u ∘ e.chart.symm) z i j at hh
  have h₀ := lie_value (R := R) hz (s₃ i) (s₃ j)
  change _ = R.u x₀ * bulk e d i j z + (currentTerm e R i j z + currentTerm e R j i z) / 2 -
    tensorLie 𝑈 (tensorForm 𝐶 d) z (s₃ i) (s₃ j)
  rw [h₀,← hh]
  linear_combination h

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
