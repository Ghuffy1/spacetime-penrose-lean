import JSPPenrose.VelocityTrace

/-! Contraction of the connection variation and its spatial derivative in a parallel frame. -/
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

def contracted (d : SmoothInitialData X) (A : Operator X) (W : SpatialVectorField X) :
    Operator X := fun x => dop d A W x + dop d A W x - directional d A W x

namespace MetricJet
include H

lemma contracted_reg (hw : Regular W) : SmoothOp (contracted d A W) := by
  intro V hv x
  have ha := dop_reg d H.smooth hw V hv x
  exact (ha.add_section ha).sub_section (directional_reg H.smooth H.symmetric hw V hv x)

lemma contracted_pair (hu : Regular U) (hw : Regular W) :
    pair d (applyField (contracted d A W) U) U = pair d (C U U) W := by
  funext x
  change 𝑔 x ((P₁ W x + P₁ W x - directional d A W x) (U x)) (U x) =
    𝑔 x (C U U x) (W x)
  rw [sub_apply,add_apply,directional_apply H.smooth H.symmetric hu,map_sub,map_add,
    sub_apply,add_apply,H.repeated hu hw,two_mul]

lemma contracted_trace (ht : Diverges d A T) (hw : Regular W) :
    (fun y => tr (contracted d A W y)) =
      (fun y => 2 * pair d T W y + along W trA y) := by
  funext x
  rw [contracted,Dust.tr_minus,Dust.tr_plus,dop_trace H.smooth H.symmetric ht hw,
    directional_trace H.smooth H.symmetric,pair,along]
  ring

lemma contracted_derivative (E : Frame d x B) (ht : Diverges d A T) (hw : Regular W)
    (u : SpatialTangent x) :
    ∑ i, δ (pair d (C (B i) (B i)) W) x u =
      δ (fun y => 2 * pair d T W y + along W trA y) x u := by
  rw [← H.contracted_trace ht hw, Parallel.derivative E (H.contracted_reg hw)]
  exact Finset.sum_congr rfl fun i _ => by rw [H.contracted_pair (E.flat i).reg hw]

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
