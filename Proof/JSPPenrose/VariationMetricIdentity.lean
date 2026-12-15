import JSPPenrose.VariationMetricTransport
import JSPPenrose.VariationMetricSpace
import JSPPenrose.VariationMetricScalar

/-! The full metric adjoint identity prior to imposing any stationary equations. -/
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

def current (R : Potentials d) (f : X → ℝ) (V W : SpatialVectorField X) : SpatialVectorField X :=
  timeCurrent R f V W + spaceCurrent R f V W

lemma current_reg (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    Regular (current R f V W) :=
  fun x => (timeCurrent_regular R hf h k x).add_section (spaceCurrent_regular R hf h k x)

omit [T2Space X] in
lemma current_zero (R : Potentials d) (V W : SpatialVectorField X) (hx : x ∉ tsupport f) :
    current R f V W x = 0 := by
  rw [current,Pi.add_apply,timeCurrent_zero R V W hx,
    spaceCurrent_zero R V W (test_vanishes (d := d) hx).1,add_zero]

omit [T2Space X] in
lemma div_spaceCurrent (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    d.vectorDivergence (spaceCurrent R f V W) x = space d f V W x (R.Y x) -
      2 * f x * (MetricCoefficient R x (V x) (W x) - timeCoeff R V W x) := by
  have hg := traceG_reg d hf h k
  have hk := traceK_reg d hf h k
  have ha := reg_act d hf h k (raised_regular d R.shift) x
  have hb := (hk x).smul_section (R.shift x)
  have hc := (hg x).smul_section (raised_regular d R.shift x)
  rw [spaceCurrent,d.vectorDivergence_sub ((hb.add_section hc).mdifferentiableAt (by simp))
    ((ha.add_section ha).mdifferentiableAt (by simp)),
    d.vectorDivergence_add (hb.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    d.vectorDivergence_add (ha.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((hk x).mdifferentiableAt (by simp))
      ((R.shift x).mdifferentiableAt (by simp)),trace_raised R hg,act_raised R hf h k]
  simp only [space,frame,transport,MetricCoefficient,timeCoeff,algebraic,sub_apply,add_apply,
    smul_apply,smul_eq_mul,symDeriv_apply d h k,d.metric.symm x (R.Y x)]
  rw [traceK,traceG,pair]
  ring

theorem div_current (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    d.vectorDivergence (current R f V W) x =
      pairing R (time d f V W) (space d f V W) x +
      f x * (-2 * MetricCoefficient R x (V x) (W x)) := by
  rw [current,d.vectorDivergence_add ((timeCurrent_regular R hf h k x).mdifferentiableAt (by simp))
    ((spaceCurrent_regular R hf h k x).mdifferentiableAt (by simp)),
    div_timeCurrent R hf h k,div_spaceCurrent R hf h k,pairing]
  ring

lemma coefficient_continuous (R : Potentials d) (h : Regular V) (k : Regular W) :
    Continuous (fun x => -2 * MetricCoefficient R x (V x) (W x)) := by
  have ht : C∞ (fun _ : X => (1:ℝ)) := contMDiff_const
  have hd : C∞ (d.vectorDivergence (current R (fun _ => 1) V W)) :=
    fun y => d.vectorDivergence_smoothAt (current_reg R ht h k y)
  have hp := continuous_pairing R (time_regular d ht h k) (space_regular d ht h k)
  apply (hd.continuous.sub hp).congr
  intro x
  rw [Pi.sub_apply,div_current R ht h k,one_mul,add_sub_cancel_left]

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
