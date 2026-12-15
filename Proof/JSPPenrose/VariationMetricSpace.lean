import JSPPenrose.VariationMetricTime

/-! Spatial constraint component for a metric variation, including the frame and volume corrections. -/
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

def symDeriv (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  δ (fun y => d.secondFundamentalForm y (V y) (W y)) x -
    (d.secondFundamentalForm x (W x)).comp (d.connection V x) -
    (d.secondFundamentalForm x (V x)).comp (d.connection W x)

omit [T2Space X] in
lemma symDeriv_apply (d : SmoothInitialData X) (h : Regular V) (k : Regular W)
    (x : X) (v : SpatialTangent x) :
    symDeriv d V W x v = d.secondFundamentalDerivative x v (V x) (W x) := by
  rw [d.secondFundamentalDerivative_apply v ((h x).mdifferentiableAt (by simp))
    ((k x).mdifferentiableAt (by simp)),tensorDerivativeOnFields,
    d.tensor_symmetric x (d.connection V x v)]
  rfl

def transport (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  symDeriv d V W x -
    (d.secondFundamentalDerivative x (V x) (W x) + d.secondFundamentalDerivative x (W x) (V x))

def frame (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.momentumCovector x (W x) • d.metric.inner x (V x) +
    d.momentumCovector x (V x) • d.metric.inner x (W x)

def space (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :=
  (2 * f x) • transport d V W x + δ (traceK d f V W) x -
  (2:ℝ) • d.secondFundamentalForm x (A d f V W x) +
  d.secondFundamentalForm x (d.gradient (traceG d f V W) x) +
  traceG d f V W x • d.momentumCovector x - f x • frame d V W x

omit [T2Space X] in
lemma reg_transport (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    smoothCovector (transport d V W) := by
  intro U hu
  simp only [transport,sub_apply,add_apply,symDeriv_apply d h k]
  exact fun x => (d.secondFundamentalDerivative_smoothAt (hu x) (h x) (k x)).sub
    ((d.secondFundamentalDerivative_smoothAt (h x) (k x) (hu x)).add
      (d.secondFundamentalDerivative_smoothAt (k x) (h x) (hu x)))

lemma space_regular (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    smoothCovector (space d f V W) := by
  intro U hu
  have hj : smoothCovector d.momentumCovector := fun Z hz x => d.momentumCovector_smoothAt (hz x)
  have hl : C∞ (fun x => frame d V W x (U x)) :=
    ((hj W k).mul (pair_reg d h hu)).add ((hj V h).mul (pair_reg d k hu))
  have hg : Regular (d.gradient (traceG d f V W)) :=
    fun x => d.gradient_smooth (traceG_reg d hf h k x)
  have hk : Regular (d.gradient (traceK d f V W)) :=
    fun x => d.gradient_smooth (traceK_reg d hf h k x)
  have hm : C∞ (fun x => δ (traceK d f V W) x (U x)) := by
    have he : (fun x => δ (traceK d f V W) x (U x)) = pair d (d.gradient (traceK d f V W)) U :=
      funext fun x => (d.gradient_pairing _ x (U x)).symm
    rw [he]
    exact pair_reg d hk hu
  exact ((((((contMDiff_const.mul hf).mul (reg_transport d h k U hu)).add hm).sub
    (contMDiff_const.mul (reg_tensor d (reg_A d hf h k) hu))).add (reg_tensor d hg hu)).add
    ((traceG_reg d hf h k).mul (hj U hu))).sub (hf.mul hl)

omit [T2Space X] in
lemma space_zero (d : SmoothInitialData X) (V W : SpatialVectorField X)
    (hx : x ∉ tsupport f) : space d f V W x = 0 := by
  have ht : x ∉ tsupport (traceG d f V W) := fun t => hx (traceG_support d V W t)
  have hk : x ∉ tsupport (traceK d f V W) := fun t => hx (traceK_support d V W t)
  obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) ht
  have hl : δ (traceK d f V W) x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← d.gradient_pairing,(test_vanishes (d := d) hk).2.1,map_zero,zero_apply]
  rw [space,A_zero d V W hx,(test_vanishes (d := d) hx).1,hz,hg,hl]
  simp

lemma onCompact (d : SmoothInitialData X) (hf : InteriorTest f) (h : Regular V) (k : Regular W) :
    OnCompact (tsupport f) (time d f V W) (space d f V W) :=
  ⟨hf.2.1,hf.2.2,time_regular d hf.1 h k,space_regular d hf.1 h k,
    fun _ hx => ⟨time_zero d hf.1 h k hx,space_zero d V W hx⟩⟩

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
