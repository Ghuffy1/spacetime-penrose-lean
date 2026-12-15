import JSPPenrose.DirectionsStress

/-! Scalar multiples of the identity as a metric or a trace-reversed tensor direction. -/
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

def isotropic (f : X → ℝ) : Operator X := fun y => f y • ContinuousLinearMap.id ℝ _

omit [T2Space X]

lemma iso_reg (hf : C∞ f) : SmoothOp (isotropic f) :=
  fun _ hv y => (hf y).smul_section (hv y)

lemma iso_symm (d : SmoothInitialData X) (f : X → ℝ) : Dust.Symmetric d (isotropic f) := by
  intro y v u
  simp only [isotropic,smul_apply,id_apply,map_smul,d.metric.symm y v u]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma iso_trace (f : X → ℝ) :
    Dust.trace (isotropic f) = (3:ℝ) • f := by
  funext y
  rw [Dust.trace,isotropic,Dust.tr_scale,id_trace,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma iso_time (f : X → ℝ) :
    tr (((isotropic f) x).comp (S x)) = f x * τ x := by
  rw [isotropic,smul_comp,id_comp,Dust.tr_scale]
  rfl

lemma iso_div (hf : C∞ f) (hv : Flat d x V) :
    HasDiv d x (applyField (isotropic f) V) (δ f x (V x)) :=
  (hv.zero.scale hf).congr (by rw [mul_zero,zero_add])

lemma pure (d : SmoothInitialData X) (hf : C∞ f) :
    Good d 0 (isotropic (-f)) 0 :=
  stress (iso_reg hf.neg) (iso_symm _ _)

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
