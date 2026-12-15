import JSPPenrose.VariationConformal
import JSPPenrose.NormalizeAtom

/-! The compact trace-reversed second fundamental form tests and their local divergence coefficients. -/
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

def stressTime (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :=
  -2 * f x * d.secondFundamentalForm x (V x) (W x)

def contracted (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.metric.inner x (d.connection V x (W x)) +
    d.vectorDivergence W x • d.metric.inner x (V x)

def stressSpace (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :=
  f x • (contracted d V W x + contracted d W V x) +
    pair d (d.gradient f) W x • d.metric.inner x (V x) +
    pair d (d.gradient f) V x • d.metric.inner x (W x)

lemma regular_contracted (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    smoothCovector (contracted d V W) := by
  intro U hu
  have hs : Regular (d.covariantDerivative W V) := fun x =>
    d.connection_apply_smooth (k x) (h x)
  have hd : C∞ (d.vectorDivergence W) := fun x => d.vectorDivergence_smoothAt (k x)
  exact (pair_reg d hs hu).add (hd.mul (pair_reg d h hu))

omit [T2Space X] in
lemma reg_tensor (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    C∞ (fun x => d.secondFundamentalForm x (V x) (W x)) :=
  fun x => tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt (h x) (k x)

lemma stress_compact (d : SmoothInitialData X) (hf : InteriorTest f) (h : Regular V)
    (k : Regular W) : OnCompact (tsupport f) (stressTime d f V W) (stressSpace d f V W) := by
  refine ⟨hf.2.1,hf.2.2,(contMDiff_const.mul hf.1).mul (reg_tensor d h k),?_,?_⟩
  · intro U hu
    have hg : Regular (d.gradient f) := fun x => d.gradient_smooth (hf.1 x)
    exact ((hf.1.mul ((regular_contracted d h k U hu).add
      (regular_contracted d k h U hu))).add
        ((pair_reg d hg k).mul (pair_reg d h hu))).add
          ((pair_reg d hg h).mul (pair_reg d k hu))
  intro x hx
  obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) hx
  simp [stressTime,stressSpace,hz,hg,pair]

def shiftCoeff (R : Potentials d) (x : X) (v z : SpatialTangent x) :=
  d.metric.inner x (d.connection R.Y x v) z +
  d.metric.inner x v (d.connection R.Y x z) + 2 * R.u x * d.secondFundamentalForm x v z

omit [T2Space X] in
lemma shift_smooth (R : Potentials d) (h : Regular V) (k : Regular W) :
    C∞ (fun x => shiftCoeff R x (V x) (W x)) := by
  have hp : Regular (d.covariantDerivative V R.Y) := fun x =>
    d.connection_apply_smooth (h x) (R.shift x)
  have hq : Regular (d.covariantDerivative W R.Y) := fun x =>
    d.connection_apply_smooth (k x) (R.shift x)
  exact ((pair_reg d hp k).add (pair_reg d h hq)).add
    ((contMDiff_const.mul R.lapse).mul (reg_tensor d h k))

omit [T2Space X] in
lemma stress_identity (R : Potentials d) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    d.vectorDivergence (f • atom R V W) x =
      pairing R (stressTime d f V W) (stressSpace d f V W) x +
      f x * shiftCoeff R x (V x) (W x) := by
  rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
    ((atom_regular R h k x).mdifferentiableAt (by simp)),atom,
    d.vectorDivergence_add ((term_regular R h k x).mdifferentiableAt (by simp))
    ((term_regular R k h x).mdifferentiableAt (by simp)),div_term R h k,div_term R k h,
    d.metric.symm x (W x) (d.connection R.Y x (V x))]
  have ht (U Z : SpatialVectorField X) : term R U Z x = pair d U R.Y x • Z x := rfl
  simp only [Pi.add_apply,ht,map_add,map_smul,smul_eq_mul,pairing,
    stressTime,stressSpace,contracted,productDiv,shiftCoeff,pair,add_apply,smul_apply,
    d.gradient_pairing]
  ring

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
