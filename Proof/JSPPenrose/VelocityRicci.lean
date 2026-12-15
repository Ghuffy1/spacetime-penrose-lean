import JSPPenrose.VelocityQuadratic
import JSPPenrose.TwistTraceExchange

/-! The Ricci velocity on fixed fields and its simplification at a parallel point. -/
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

lemma ricci (hv : Regular V) (hw : Regular W) :
    ∃ f, Jet (fun t => ric (D t) V W) f ∧ ∀ x, Flat d x V → Flat d x W →
      f x = d.vectorDivergence (C W V) x - along W (along V trA) x := by
  obtain ⟨a,ha,he⟩ := H.quadratic hv hw
  have hd := H.div_moving (H.connection hw hv)
  have hh := (hd.sub ha).sub ((H.div_fixed hv).diff hw)
  refine ⟨_,hh.congr ?_ rfl,?_⟩
  · funext t y
    change (D t).vectorDivergence ((D t).covariantDerivative W V) y -
      tr (((D t).connection V y).comp ((D t).connection W y)) -
      δ ((D t).vectorDivergence V) y (W y) = (D t).ricciValue y (V y) (W y)
    rw [Twist.divergence_exchange (D t) (hw y) (hv y),tr,sub_sub_cancel]
  intro x hx hy
  change d.vectorDivergence (C W V) x + along ((D 0).covariantDerivative W V) trA x -
    a x - along W (along V trA) x = _
  rw [he x hx hy,H.zero,along,covariantDerivative_apply,hx.jet,zero_apply,map_zero,
    add_zero,sub_zero]

lemma ricci_raise (hv : Regular V) :
    ∃ W, VectorJet (fun t => applyField (ricOp (D t)) V) W := by
  apply H.raise
  intro U hu x
  obtain ⟨f,hf,_⟩ := H.ricci hv hu
  apply (hf.admits x).local_eq
  filter_upwards with y t
  change (D t).ricciValue y (V y) (U y) =
    (D t).metric.inner y (U y) (ricOp (D t) y (V y))
  rw [(D t).metric.symm,ric_inner]

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
