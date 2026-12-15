import JSPPenrose.VariationMetricTime

/-! The scalar curvature and volume terms in the metric adjoint, with both integrations by parts. -/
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

def timeCurrent (R : Potentials d) (f : X → ℝ) (V W : SpatialVectorField X) :
    SpatialVectorField X :=
  R.u • A d f V W - act d f V W (d.gradient R.u) + scalarCurrent d R.u (traceG d f V W)

def timeCoeff (R : Potentials d) (V W : SpatialVectorField X) (x : X) :=
  d.hessianTensor R.u x (V x) (W x) - d.laplacian R.u x * d.metric.inner x (V x) (W x) +
    R.u x * algebraic d V W x

lemma timeCurrent_regular (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    Regular (timeCurrent R f V W) := by
  have hg : Regular (d.gradient R.u) := fun x => d.gradient_smooth (R.lapse x)
  exact fun x => (((R.lapse x).smul_section (reg_A d hf h k x)).sub_section
    (reg_act d hf h k hg x)).add_section (regular_scalar d R.lapse (traceG_reg d hf h k) x)

omit [T2Space X] in
lemma timeCurrent_zero (R : Potentials d) (V W : SpatialVectorField X)
    (hx : x ∉ tsupport f) : timeCurrent R f V W x = 0 := by
  have ht : x ∉ tsupport (traceG d f V W) := fun t => hx (traceG_support d V W t)
  obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) ht
  change R.u x • A d f V W x - act d f V W (d.gradient R.u) x +
    (traceG d f V W x • d.gradient R.u x - R.u x • d.gradient (traceG d f V W) x) = 0
  rw [A_zero d V W hx,act_zero d V W _ (test_vanishes (d := d) hx).1,hz,hg]
  simp

lemma div_timeCurrent (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    d.vectorDivergence (timeCurrent R f V W) x =
      R.u x * time d f V W x - 2 * f x * timeCoeff R V W x := by
  have hg : Regular (d.gradient R.u) := fun y => d.gradient_smooth (R.lapse y)
  have ha := reg_A d hf h k x
  have hb := (R.lapse x).smul_section ha
  have hc := reg_act d hf h k hg x
  have ht := traceG_reg d hf h k
  rw [timeCurrent,d.vectorDivergence_add ((hb.sub_section hc).mdifferentiableAt (by simp))
    ((regular_scalar d R.lapse ht x).mdifferentiableAt (by simp)),
    d.vectorDivergence_sub (hb.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
    div_act d hf h k hg,scalar_div d R.lapse ht,d.metric.symm x (A d f V W x),d.gradient_pairing,
    d.metric.symm x (V x),← d.hessianTensor_apply,← d.hessianTensor_apply,
    hess_symmetric d R.lapse k h,timeCoeff,time,traceG,pair]
  ring

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
