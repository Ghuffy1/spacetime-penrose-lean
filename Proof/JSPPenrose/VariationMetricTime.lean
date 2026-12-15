import JSPPenrose.VariationDivergence
import JSPPenrose.VariationDyad

/-! Densitized time component of a pure metric variation on a symmetric product. -/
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

def traceG (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :=
  2 * f x * pair d V W x

def traceK (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :=
  2 * f x * d.secondFundamentalForm x (V x) (W x)

def algebraic (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  -d.ricciValue x (V x) (W x) + 2 *
    (d.secondFundamentalForm x (shape d x (V x)) (W x) -
      tau d x * d.secondFundamentalForm x (V x) (W x)) +
    d.intrinsicEnergyDensity x * d.metric.inner x (V x) (W x)

def time (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :=
  d.vectorDivergence (A d f V W) x - d.laplacian (traceG d f V W) x +
    2 * f x * algebraic d V W x

omit [T2Space X] in
lemma traceG_reg (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    C∞ (traceG d f V W) := (contMDiff_const.mul hf).mul (pair_reg d h k)

omit [T2Space X] in
lemma traceK_reg (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    C∞ (traceK d f V W) := (contMDiff_const.mul hf).mul (reg_tensor d h k)

omit [T2Space X] in
lemma traceG_support (d : SmoothInitialData X) (V W : SpatialVectorField X) :
    tsupport (traceG d f V W) ⊆ tsupport f := by
  refine closure_mono ?_
  intro x hx h
  exact hx (show traceG d f V W x = 0 by rw [traceG,show f x = 0 from h,mul_zero,zero_mul])

omit [T2Space X] in
lemma traceK_support (d : SmoothInitialData X) (V W : SpatialVectorField X) :
    tsupport (traceK d f V W) ⊆ tsupport f := by
  refine closure_mono ?_
  intro x hx h
  exact hx (show traceK d f V W x = 0 by rw [traceK,show f x = 0 from h,mul_zero,zero_mul])

lemma time_regular (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    C∞ (time d f V W) := by
  have ht : C∞ (tau d) := fun x => d.intrinsicTrace_smoothAt (d.tensor_smooth.contMDiffAt (x := x))
  have ha : C∞ (algebraic d V W) :=
    (((regular_ricci d h k).neg).add (contMDiff_const.mul
      ((reg_tensor d (raised_regular d h) k).sub (ht.mul (reg_tensor d h k))))).add
        (d.intrinsicEnergyDensity_smooth.mul (pair_reg d h k))
  have hr : C∞ (d.vectorDivergence (A d f V W)) :=
    fun x => d.vectorDivergence_smoothAt (reg_A d hf h k x)
  have hl : C∞ (d.laplacian (traceG d f V W)) :=
    fun x => d.laplacian_smoothAt (traceG_reg d hf h k x)
  exact (hr.sub hl).add ((contMDiff_const.mul hf).mul ha)

lemma time_zero (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W)
    (hx : x ∉ tsupport f) : time d f V W x = 0 := by
  have ht : x ∉ tsupport (traceG d f V W) := fun t => hx (traceG_support d V W t)
  have hz : ∀ᶠ y in 𝓝 x, A d f V W y = 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact A_zero d V W hy
  rw [time,div_local_zero d (reg_A d hf h k) hz,(test_vanishes (d := d) ht).2.2,
    (test_vanishes (d := d) hx).1]
  ring

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
