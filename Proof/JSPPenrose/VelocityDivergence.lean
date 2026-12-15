import JSPPenrose.VelocityOperator
import JSPPenrose.VelocityTransport

/-! Linearization of the divergence for arbitrary moving fields. -/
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

namespace MetricJet
include H

lemma trace_gamma (E : Frame d x B) (hv : Regular V) :
    ∑ i, 𝑔 x (C (B i) V x) (B i x) = along V trA x := by
  rw [along,← directional_trace H.smooth H.symmetric,trace_dual d _ _ E.resolve]
  exact Finset.sum_congr rfl fun i _ => by
    rw [H.diagonal (E.flat i).reg hv,directional_apply H.smooth H.symmetric (E.flat i).reg]

lemma div_fixed (hv : Regular V) :
    Jet (fun t => (D t).vectorDivergence V) (along V trA) := by
  have h : OperatorJet (fun t => (D t).connection V) (fun U => C U V) :=
    fun _ hu => H.connection hu hv
  exact h.trace d (fun _ _ E => H.trace_gamma E hv)

lemma div_moving (hy : VectorJet Y V) :
    Jet (fun t => (D t).vectorDivergence (Y t))
      (fun y => d.vectorDivergence V y + along (Y 0) trA y) := by
  have h : OperatorJet (fun t => (D t).connection (Y t))
      (fun U => ∇ U V + C U (Y 0)) :=
    fun _ hu => H.transport hu hy
  apply h.trace d
  intro ι _ y B E
  simp only [Pi.add_apply,map_add,add_apply,Finset.sum_add_distrib]
  rw [H.trace_gamma E (hy.slices 0),divergence_frame E]
  rfl

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
