import JSPPenrose.VariationMetricTime

/-! Resolving the transport terms from the spatial constraint on symmetric products. -/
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

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

open ContinuousLinearMap
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 105000

namespace MetricTest
variable {U Z : SpatialVectorField X}

def spaceCurrent (R : Potentials d) (f : X → ℝ) (V W : SpatialVectorField X) :
    SpatialVectorField X :=
  traceK d f V W • R.Y + traceG d f V W • raised d R.Y -
    (act d f V W (raised d R.Y) + act d f V W (raised d R.Y))

omit [T2Space X] in
lemma spaceCurrent_regular (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    Regular (spaceCurrent R f V W) := by
  have ha := reg_act d hf h k (raised_regular d R.shift)
  exact fun x => (((traceK_reg d hf h k x).smul_section (R.shift x)).add_section
    ((traceG_reg d hf h k x).smul_section (raised_regular d R.shift x))).sub_section
      ((ha x).add_section (ha x))

omit [T2Space X] in
lemma spaceCurrent_zero (R : Potentials d) (V W : SpatialVectorField X)
    (hx : f x = 0) : spaceCurrent R f V W x = 0 := by
  change traceK d f V W x • R.Y x + traceG d f V W x • raised d R.Y x -
    (act d f V W (raised d R.Y) x + act d f V W (raised d R.Y) x) = 0
  rw [act_zero d V W _ hx,traceK,traceG,hx]
  simp

omit [T2Space X] in
lemma act_raised (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    d.vectorDivergence (act d f V W (raised d R.Y)) x =
      d.secondFundamentalForm x (A d f V W x) (R.Y x) + f x *
        (d.secondFundamentalDerivative x (V x) (W x) (R.Y x) +
        d.secondFundamentalForm x (d.connection R.Y x (V x)) (W x) +
        (d.secondFundamentalDerivative x (W x) (V x) (R.Y x) +
        d.secondFundamentalForm x (V x) (d.connection R.Y x (W x)))) := by
  rw [div_act d hf h k (raised_regular d R.shift),d.metric.symm x (A d f V W x),
    raised_pair,d.tensor_symmetric x (R.Y x) (A d f V W x),d.metric.symm x (V x),
    raised_deriv R.shift,raised_deriv R.shift,d.secondFundamentalDerivative_symmetric x _ (R.Y x),
    d.secondFundamentalDerivative_symmetric x _ (R.Y x),
    d.tensor_symmetric x (d.connection R.Y x (W x))]

omit [T2Space X] in
lemma trace_raised (R : Potentials d) (hf : C∞ f) (x : X) :
    d.vectorDivergence (f • raised d R.Y) x =
      d.secondFundamentalForm x (d.gradient f x) (R.Y x) +
        f x * (d.momentumCovector x (R.Y x) + δ (tau d) x (R.Y x) +
          tr ((shape d x).comp (d.connection R.Y x))) := by
  rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
    ((raised_regular d R.shift x).mdifferentiableAt (by simp)),divergence_raised R.shift,
    d.momentumCovector_apply,← d.gradient_pairing,d.metric.symm,raised_pair,d.tensor_symmetric,
    tau,sub_add_cancel]
  ring

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
