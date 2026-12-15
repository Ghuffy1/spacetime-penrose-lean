import JSPPenrose.PolynomialMetric
import JSPPenrose.VelocityConstraint

/-! A family of smooth initial data realizing two prescribed covariant velocities. -/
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

namespace Polynomial

def tensor (d : SmoothInitialData X) (L : Operator X) (t : ℝ) : Bilinear X :=
  fun y => d.secondFundamentalForm y +
    t • (lower d L y - halfTrace L y • d.metric.inner y)

omit [T2Space X] in
lemma tensor_value (d : SmoothInitialData X) (L : Operator X) (t : ℝ)
    (v w : SpatialTangent x) :
    tensor d L t x v w = d.secondFundamentalForm x v w +
      t * (d.metric.inner x (L x v) w - (Dust.trace L x / 2) * d.metric.inner x v w) := by
  simp only [tensor,add_apply,smul_apply,sub_apply,smul_eq_mul]
  rfl

omit [T2Space X] in
lemma tensor_symmetric (hs : Dust.Symmetric d L) (t : ℝ) (v w : SpatialTangent x) :
    tensor d L t x v w = tensor d L t x w v := by
  rw [tensor_value,tensor_value,d.tensor_symmetric,d.metric.symm x v w,hs x v w]

omit [T2Space X] in
lemma tensor_reg (d : SmoothInitialData X) (hv : Regular V) (hw : Regular W) :
    C∞ (fun y => d.secondFundamentalForm y (V y) (W y)) :=
  fun _ => tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt (hv _) (hw _)

lemma tensor_smooth (d : SmoothInitialData X) (h : SmoothOp L) (t : ℝ) :
    Smooth (tensor d L t) := by
  apply smooth_of_global
  intro V W hv hw
  simp_rw [tensor_value]
  exact (tensor_reg d hv hw).add (contMDiff_const.mul
    ((pair_reg d (h _ hv) hw).sub ((half_regular d h).mul (pair_reg d hv hw))))

structure Fields (d : SmoothInitialData X) (A L : Operator X) : Prop where
  metric_reg : SmoothOp A
  metric_symm : Dust.Symmetric d A
  tensor_reg : SmoothOp L
  tensor_symm : Dust.Symmetric d L

def data (h : Fields d A L) (t : ℝ) : SmoothInitialData X where
  metric := {
    inner := metric d A t
    symm _ := symmetric h.metric_symm t
    pos _ := positive h.metric_symm t
    isVonNBounded y := bounded (metric d A t) y (positive h.metric_symm t)
    contMDiff := metric_smooth h.metric_reg h.metric_symm t
  }
  secondFundamentalForm := tensor d L t
  tensor_symmetric _ := tensor_symmetric h.tensor_symm t
  tensor_smooth := tensor_smooth d h.tensor_reg t
  compact_boundary := d.compact_boundary

end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
