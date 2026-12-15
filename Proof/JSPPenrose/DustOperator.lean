import JSPPenrose.DustPressure
import JSPPenrose.DustMetric

/-! Endomorphism form of the trace-reversed tensor variation and a trace formula for its rank-one term. -/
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

variable (d) in
def lower : Operator X := fun x =>
  (2:ℝ) • squared d x - ricOp d x - τ x • S x

variable (d) in
def matter (ε : ℝ) : Operator X := fun x =>
  (μ x + ε)⁻¹ • (J x).smulRight (j x)

variable (d) in
def deformation (f : X → ℝ) (ε : ℝ) : Operator X := fun x =>
  d.connection (d.gradient f) x - d.laplacian f x • ContinuousLinearMap.id ℝ _ +
    f x • (lower d x + matter d ε x + (μ x - N x) • ContinuousLinearMap.id ℝ _)

omit [T2Space X]

lemma apply_deformation (d : SmoothInitialData X) (f : X → ℝ) (ε : ℝ)
    (V : SpatialVectorField X) :
    applyField (deformation d f ε) V = pressure d f ε V := by
  funext y
  simp only [applyField,deformation,lower,squared,matter,add_apply,sub_apply,smul_apply,
    id_apply,smulRight_apply,comp_apply,pressure,covariantDerivative_apply,gravity,
    Pi.add_apply,Pi.sub_apply,stress]
  change _ = d.connection (d.gradient f) y (V y) - d.laplacian f y • V y +
    f y • ((2:ℝ) • shape d y (shape d y (V y)) - ricOp d y (V y) -
      tau d y • shape d y (V y) +
      (d.momentumCovector y (V y) / (d.intrinsicEnergyDensity y + ε)) • current d y +
      (d.intrinsicEnergyDensity y - d.intrinsicTensorNormSq d.secondFundamentalForm y) • V y)
  rw [smul_smul,div_eq_inv_mul]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma tr_scale (a : ℝ) (A : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (a • A) = a * tr A := by
  change LinearMap.trace ℝ (SpatialTangent x) (a • A.toLinearMap) = _
  rw [map_smul,smul_eq_mul]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma tr_plus (A C : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (A + C) = tr A + tr C := by
  change LinearMap.trace ℝ (SpatialTangent x) (A.toLinearMap + C.toLinearMap) = _
  rw [map_add];rfl

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma tr_minus (A C : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (A - C) = tr A - tr C := by
  change LinearMap.trace ℝ (SpatialTangent x) (A.toLinearMap - C.toLinearMap) = _
  rw [map_sub];rfl

lemma matter_trace (ε : ℝ) (x : X) :
    tr ((matter d ε x).comp (S x)) = K x (j x) (j x) / (μ x + ε) := by
  have he : (matter d ε x).comp (S x) =
      (μ x + ε)⁻¹ • ((J x).comp (S x)).smulRight (j x) := by
    ext
    rfl
  rw [he,tr_scale]
  change (μ x + ε)⁻¹ * LinearMap.trace ℝ (SpatialTangent x)
    (((J x).comp (S x)).toLinearMap.smulRight (j x)) = _
  rw [LinearMap.trace_smulRight,div_eq_inv_mul]
  change _ * J x (S x (j x)) = _
  rw [← current_pair,d.metric.symm,shape_pair]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
