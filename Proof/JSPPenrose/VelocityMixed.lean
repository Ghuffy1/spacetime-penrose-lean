import JSPPenrose.VelocityTau

/-! Differentiating the trace pairing of the metric variation with the shape operator. -/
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

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

local notation "∇" => d.covariantDerivative
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)
variable (H : MetricJet d D A)

local notation "C" => gamma D
local notation "P₁" => dop d A

variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}
  {L : Operator X} {T : SpatialVectorField X}
local notation "trA" => Dust.trace A

variable {M₁ : ℝ → Operator X} {r : SpatialVectorField X → SpatialVectorField X}

local notation "S" => shape d
local notation "K" => d.secondFundamentalForm
local notation "τ" => tau d
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "𝒟" => d.secondFundamentalDerivative
local notation "𝑡" => Dust.trace L

local notation "𝑅" => shapeRate d A L
local notation "𝑠" => Dust.traceShape d A
variable (G₁ : TensorJet d D A L)

local notation "𝑗" => d.momentumCovector

def composeShape (d : SmoothInitialData X) (A : Operator X) : Operator X :=
  fun y => (shape d y).comp (A y)

omit [T2Space X] in
lemma composeShape_reg (d : SmoothInitialData X) (h : SmoothOp A) :
    SmoothOp (composeShape d A) :=
  fun _ hv => raised_regular d (h _ hv)

lemma mixed_reg (d : SmoothInitialData X) (h : SmoothOp A) :
    C∞ (Dust.traceShape d A) := trace_reg d (composeShape_reg d h)

omit [T2Space X] in
lemma mixed_flat (h : SmoothOp A) (hv : Flat d x V) (w : SpatialTangent x) :
    δ (pair d (applyField (composeShape d A) V) V) x w =
      𝒟 x w (V x) (A x (V x)) + 𝑔 x (P₁ V x w) (S x (V x)) := by
  have he : applyField (composeShape d A) V = raised d (applyField A V) := rfl
  rw [he,derivative_pair (raised_regular d (h _ hv.reg)) hv.reg,hv.jet,zero_apply,
    map_zero,add_zero,raised_deriv (h _ hv.reg),dop_apply,hv.jet,zero_apply,map_zero,sub_zero,
    ← Parallel.self,shape_pair,d.secondFundamentalDerivative_symmetric]
  rfl

lemma mixed_derivative (h : SmoothOp A) (hs : Dust.Symmetric d A) (E : Frame d x B)
    (W : SpatialVectorField X) :
    δ 𝑠 x (W x) =
      (∑ i, 𝒟 x (W x) (B i x) (A x (B i x))) + tr ((S x).comp (directional d A W x)) := by
  have he := Parallel.derivative E (composeShape_reg d h) (W x)
  rw [show Dust.traceShape d A = (fun y => tr (composeShape d A y)) from rfl,
    he,trace_dual d _ _ E.resolve,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mixed_flat h (E.flat i),comp_apply,directional_apply h hs (E.flat i).reg,Parallel.self]

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
