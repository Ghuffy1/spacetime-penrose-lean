import JSPPenrose.VelocityShape

/-! Mean curvature and squared norm of the second fundamental form along a variation. -/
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

lemma OperatorJet.of_end (d : SmoothInitialData X) (h : OperatorJet M₁ (applyField L)) :
    Jet (fun t y => tr (M₁ t y)) (fun y => tr (L y)) := by
  apply h.trace d
  intro ι _ y B E
  exact (trace_dual d _ _ E.resolve _).symm

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma id_trace (x : X) : tr (ContinuousLinearMap.id ℝ (SpatialTangent x)) = 3 := by
  have hd : Module.finrank ℝ (SpatialTangent x) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  change LinearMap.trace ℝ (SpatialTangent x) LinearMap.id = 3
  rw [LinearMap.trace_id,hd]
  norm_num

omit [T2Space X] in
lemma trace_shapeRate (d : SmoothInitialData X) (A L : Operator X) (x : X) :
    tr (shapeRate d A L x) = -(Dust.trace L x / 2) - 2 * Dust.traceShape d A x := by
  rw [shapeRate,Dust.tr_minus,Dust.tr_minus,Dust.tr_scale,Dust.tr_scale,
    id_trace,commute_trace,Dust.traceShape,Dust.trace]
  ring

namespace TensorJet
include G₁

lemma mean : Jet (fun t => tau (D t)) (fun y => -(𝑡 y / 2) - 2 * 𝑠 y) :=
  (G₁.op.of_end d).congr rfl (funext fun _ => trace_shapeRate d A L _)

lemma square :
    OperatorJet (fun t => squared (D t))
      (applyField (fun y => (S y).comp (𝑅 y) + (𝑅 y).comp (S y))) := by
  have h := G₁.op.comp G₁.op
  change OperatorJet (fun t => squared (D t)) (fun V =>
    applyField (shape (D 0)) (applyField 𝑅 V) +
    applyField 𝑅 (applyField (shape (D 0)) V)) at h
  rw [G₁.metric.zero] at h
  exact h

lemma norm : Jet (fun t => (D t).intrinsicTensorNormSq (D t).secondFundamentalForm)
    (fun y => 2 * tr ((𝑅 y).comp (S y))) := by
  apply (G₁.square.of_end d).congr
  · funext t y
    exact norm_trace y
  funext y
  rw [Dust.tr_plus,commute_trace,two_mul]

end TensorJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
