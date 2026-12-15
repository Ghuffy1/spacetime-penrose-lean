import JSPPenrose.VariationShift

/-! Divergence of a compact symmetric metric variation tested on a general vector field. -/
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

def rawDiv (d : SmoothInitialData X) (V W : SpatialVectorField X) : SpatialVectorField X :=
  d.covariantDerivative W V + d.vectorDivergence W • V

def A (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) : SpatialVectorField X :=
  f • (rawDiv d V W + rawDiv d W V) + pair d (d.gradient f) W • V + pair d (d.gradient f) V • W

def act (d : SmoothInitialData X) (f : X → ℝ) (V W U : SpatialVectorField X) :
    SpatialVectorField X := f • (pair d V U • W + pair d W U • V)

lemma reg_raw (d : SmoothInitialData X) (h : Regular V) (k : Regular W) : Regular (rawDiv d V W) :=
  fun x => (d.connection_apply_smooth (k x) (h x)).add_section
    ((d.vectorDivergence_smoothAt (k x)).smul_section (h x))

lemma reg_A (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    Regular (A d f V W) := by
  have hg : Regular (d.gradient f) := fun x => d.gradient_smooth (hf x)
  exact fun x => (((hf x).smul_section
    ((reg_raw d h k x).add_section (reg_raw d k h x))).add_section
      ((pair_reg d hg k x).smul_section (h x))).add_section
        ((pair_reg d hg h x).smul_section (k x))

omit [T2Space X] in
lemma reg_act (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W)
    (hu : Regular U) : Regular (act d f V W U) :=
  fun x => (hf x).smul_section (((pair_reg d h hu x).smul_section (k x)).add_section
    ((pair_reg d k hu x).smul_section (h x)))

omit [T2Space X] in
lemma act_zero (d : SmoothInitialData X) (V W U : SpatialVectorField X) (hx : f x = 0) :
    act d f V W U x = 0 := by
  change f x • (pair d V U x • W x + pair d W U x • V x) = (0 : SpatialTangent x)
  rw [hx,zero_smul]

omit [T2Space X] in
lemma A_zero (d : SmoothInitialData X) (V W : SpatialVectorField X) (hx : x ∉ tsupport f) :
    A d f V W x = 0 := by
  obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) hx
  change f x • _ + pair d (d.gradient f) W x • V x + pair d (d.gradient f) V x • W x = 0
  simp [pair,hz,hg]

omit [T2Space X] in
lemma pair_A (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :
    d.metric.inner x (A d f V W x) = stressSpace d f V W x := by
  change d.metric.inner x (f x • ((d.connection V x (W x) + d.vectorDivergence W x • V x) +
    (d.connection W x (V x) + d.vectorDivergence V x • W x)) +
    pair d (d.gradient f) W x • V x + pair d (d.gradient f) V x • W x) = _
  simp only [stressSpace,contracted,map_add,map_smul]

omit [T2Space X] in
lemma div_act (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W)
    (hu : Regular U) (x : X) :
    d.vectorDivergence (act d f V W U) x =
      d.metric.inner x (A d f V W x) (U x) + f x *
      (d.metric.inner x (d.connection U x (V x)) (W x) +
        d.metric.inner x (V x) (d.connection U x (W x))) := by
  let P : Potentials d := ⟨fun _ => 0,U,contMDiff_const,hu⟩
  have he := stress_identity P hf h k x
  rw [show act d f V W U = f • atom P V W from rfl,pair_A]
  simpa only [pairing,shiftCoeff,P,mul_zero,zero_mul,zero_add,add_zero] using he

end MetricTest
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
