import JSPPenrose.NormalizeGeneralFlux

/-! Divergence identity for a symmetric product in the trace-reversed extrinsic-curvature test. -/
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


def term (R : Potentials d) (U W : SpatialVectorField X) := pair d U R.Y • W

def atom (R : Potentials d) (U W : SpatialVectorField X) : SpatialVectorField X :=
  term R U W + term R W U

def productDiv (d : SmoothInitialData X) (U W : SpatialVectorField X)
    (x : X) (v : SpatialTangent x) :=
  d.metric.inner x (d.connection U x (W x)) v +
    d.metric.inner x (U x) v * d.vectorDivergence W x

def atomPair (R : Potentials d) (U W : SpatialVectorField X) (x : X) :=
  -2 * R.u x * d.secondFundamentalForm x (U x) (W x) +
    productDiv d U W x (R.Y x) + productDiv d W U x (R.Y x)

omit [T2Space X] in
lemma term_regular (R : Potentials d) (h : Regular U) (k : Regular W) :
    Regular (term R U W) := fun x =>
  (pair_reg d h R.shift x).smul_section (k x)

omit [T2Space X] in
lemma atom_regular (R : Potentials d) (h : Regular U) (k : Regular W) :
    Regular (atom R U W) := fun x =>
  (term_regular R h k x).add_section (term_regular R k h x)

omit [T2Space X] in
lemma div_term (R : Potentials d) (h : Regular U) (k : Regular W) (x : X) :
    d.vectorDivergence (term R U W) x =
      productDiv d U W x (R.Y x) + d.metric.inner x (U x) (d.connection R.Y x (W x)) := by
  rw [term,d.vectorDivergence_smul ((pair_reg d h R.shift x).mdifferentiableAt (by simp))
    ((k x).mdifferentiableAt (by simp)),derivative_pair h R.shift,productDiv,pair]
  ring

omit [T2Space X] in
lemma div_atom (H : Equations R) (h : Regular U) (k : Regular W) (x : X) :
    d.vectorDivergence (atom R U W) x = atomPair R U W x := by
  rw [atom,d.vectorDivergence_add ((term_regular R h k x).mdifferentiableAt (by simp))
    ((term_regular R k h x).mdifferentiableAt (by simp)),div_term R h k,
    div_term R k h,atomPair,d.metric.symm x (W x) (d.connection R.Y x (U x))]
  linarith only [H.first x (U x) (W x)]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
