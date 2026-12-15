import JSPPenrose.DirectionsIsotropic
import JSPPenrose.DirectionsTrace

/-! The symmetric endomorphisms associated with an infinitesimal conformal change. -/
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

namespace Directions
variable {A' L' : Operator X} {T' : SpatialVectorField X}
  {p p' : Slots d → ℝ} {c₁ : ℝ}

namespace Conformal

def metric (f : X → ℝ) : Operator X := isotropic ((2:ℝ) • f)

def stressField (d : SmoothInitialData X) (f : X → ℝ) : Operator X :=
  fun y => (2*f y) • (shape d y - tau d y • ContinuousLinearMap.id ℝ _)

def flux (d : SmoothInitialData X) (f : X → ℝ) : SpatialVectorField X :=
  (-4:ℝ) • d.gradient f

omit [T2Space X]

lemma metric_apply (f : X → ℝ) (v : SpatialTangent x) :
    metric f x v = (2*f x) • v := rfl

lemma stress_apply (d : SmoothInitialData X) (f : X → ℝ) (V : SpatialVectorField X) :
    applyField (stressField d f) V = ((2:ℝ) • f) • (raised d V - tau d • V) := rfl

lemma stress_reg (d : SmoothInitialData X) (hf : C∞ f) :
    SmoothOp (stressField d f) := by
  intro V hv
  rw [stress_apply]
  have hr : C∞ ((2:ℝ) • f) := contMDiff_const.mul hf
  exact fun y => (hr y).smul_section ((raised_regular d hv y).sub_section
    ((trace_density d y).smul_section (hv y)))

lemma stress_symm (d : SmoothInitialData X) (f : X → ℝ) :
    Dust.Symmetric d (stressField d f) := by
  intro y v u
  simp only [stressField,smul_apply,sub_apply,id_apply,map_smul,map_sub,shape_pair,
    d.tensor_symmetric y v u,d.metric.symm y v u]

lemma metric_trace (f : X → ℝ) :
    Dust.trace (metric f) = (6:ℝ) • f := by
  rw [metric,iso_trace,smul_smul]
  norm_num

lemma metric_shape (d : SmoothInitialData X) (f : X → ℝ) :
    Dust.traceShape d (metric f) = ((2:ℝ) • f) * tau d := by
  funext y
  rw [Dust.traceShape,commute_trace,metric,iso_time]
  rfl

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
