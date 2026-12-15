import JSPPenrose.VelocityShape

/-! Trace algebra in dimension three for the linearized Hamiltonian constraint. -/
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

omit [T2Space X]

lemma kinetic (d : SmoothInitialData X) (A L : Operator X) (x : X) :
    tr ((shapeRate d A L x).comp (shape d x)) =
      tr ((L x).comp (shape d x)) - (Dust.trace L x / 2) * tau d x -
        2 * tr ((squared d x).comp (A x)) := by
  have he : (shapeRate d A L x).comp (shape d x) =
      (L x).comp (shape d x) - (Dust.trace L x / 2) • shape d x -
        (2:ℝ) • (A x).comp (squared d x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [shapeRate,squared,comp_apply,sub_apply,smul_apply,id_apply]
  rw [he,Dust.tr_minus,Dust.tr_minus,Dust.tr_scale,Dust.tr_scale,
    commute_trace (A x) (squared d x)]
  rfl

lemma potential (d : SmoothInitialData X) (A : Operator X) (x : X) :
    tr ((Dust.lower d x - tau d x • shape d x).comp (A x)) =
      2 * tr ((squared d x).comp (A x)) - tr ((ricOp d x).comp (A x)) -
      2 * tau d x * Dust.traceShape d A x := by
  have he : (Dust.lower d x - tau d x • shape d x).comp (A x) =
      (2:ℝ) • (squared d x).comp (A x) - (ricOp d x).comp (A x) -
      tau d x • (shape d x).comp (A x) - tau d x • (shape d x).comp (A x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [Dust.lower,comp_apply,sub_apply,smul_apply]
  simp only [he,Dust.tr_minus,Dust.tr_scale,Dust.traceShape]
  ring

lemma energy_rate (T : SpatialVectorField X) (y : X) :
    1/2 * ((2 * d.vectorDivergence T y - 2 * tr ((ricOp d y).comp (A y))) +
      ((-(𝑡 y / 2) - 2 * 𝑠 y) * τ y + τ y * (-(𝑡 y / 2) - 2 * 𝑠 y)) -
      2 * tr ((𝑅 y).comp (S y))) = Dust.hamiltonian d A L T y := by
  rw [kinetic,Dust.hamiltonian,potential]
  ring

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
