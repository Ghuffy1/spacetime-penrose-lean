import JSPPenrose.DustSlice

/-! Dyadic operators, their traces, and the divergence tested against parallel extensions. -/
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

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

variable (hd : d.SatisfiesDominantEnergyCondition)
local notation "j" => current d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "L" => d.tangentNorm

open Parallel
variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}

local notation "S" => shape d
local notation "D" => d.secondFundamentalDerivative
local notation "τ" => tau d

variable {Y Z : SpatialVectorField X}
local notation "𝑔" => d.metric.inner

variable (d) in
def dyad (f : X → ℝ) (V W : SpatialVectorField X) : Operator X := fun x =>
  f x • ((𝑔 x (V x)).smulRight (W x) + (𝑔 x (W x)).smulRight (V x))

omit [T2Space X]

lemma dyad_apply (d : SmoothInitialData X) (f : X → ℝ) (V W Y : SpatialVectorField X) :
    applyField (dyad d f V W) Y = MetricTest.act d f V W Y := rfl

lemma dyad_reg (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) :
    SmoothOp (dyad d f V W) :=
  fun _ r => MetricTest.reg_act d hf h k r

lemma dyad_symmetric (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) :
    Symmetric d (dyad d f V W) := by
  intro y u v
  simp only [dyad,smul_apply,add_apply,smulRight_apply,map_smul,map_add,smul_eq_mul]
  ring

lemma dyad_div (hf : C∞ f) (h : Regular V) (k : Regular W) (r : Flat d x Y) :
    HasDiv d x (applyField (dyad d f V W) Y) (𝑔 x (MetricTest.A d f V W x) (Y x)) := by
  refine ⟨dyad_reg d hf h k Y r.reg,?_⟩
  rw [dyad_apply,MetricTest.div_act d hf h k r.reg,r.jet]
  simp

lemma dyad_trace (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) :
    trace (dyad d f V W) = MetricTest.traceG d f V W := by
  funext y
  rw [trace,dyad,tr_scale,tr_plus]
  change f y * (LinearMap.trace ℝ (SpatialTangent y)
    ((d.metric.inner y (V y)).toLinearMap.smulRight (W y)) + LinearMap.trace ℝ (SpatialTangent y)
      ((d.metric.inner y (W y)).toLinearMap.smulRight (V y))) = _
  rw [LinearMap.trace_smulRight,LinearMap.trace_smulRight]
  change f y * (d.metric.inner y (V y) (W y) + d.metric.inner y (W y) (V y)) = _
  rw [d.metric.symm y (W y) (V y),MetricTest.traceG,pair]
  ring

lemma dyad_comp (f : X → ℝ) (V W : SpatialVectorField X)
    (T : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (T.comp (dyad d f V W x)) =
      f x * (𝑔 x (T (W x)) (V x) + 𝑔 x (T (V x)) (W x)) := by
  have he : T.comp (dyad d f V W x) = f x •
      ((𝑔 x (V x)).smulRight (T (W x)) + (𝑔 x (W x)).smulRight (T (V x))) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [comp_apply,dyad,smul_apply,add_apply,smulRight_apply,map_smul,map_add]
  rw [he,tr_scale,tr_plus]
  change f x * (LinearMap.trace ℝ (SpatialTangent x)
    ((𝑔 x (V x)).toLinearMap.smulRight (T (W x))) + LinearMap.trace ℝ (SpatialTangent x)
      ((𝑔 x (W x)).toLinearMap.smulRight (T (V x)))) = _
  rw [LinearMap.trace_smulRight,LinearMap.trace_smulRight,
    d.metric.symm x (T (W x)) (V x),d.metric.symm x (T (V x)) (W x)]
  rfl

lemma dyad_shape (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) :
    traceShape d (dyad d f V W) = MetricTest.traceK d f V W := by
  funext y
  rw [traceShape,dyad_comp,shape_pair,shape_pair,d.tensor_symmetric y (W y) (V y),
    MetricTest.traceK]
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
