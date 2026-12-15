import JSPPenrose.VelocityEvaluation
import JSPPenrose.DustSmooth

/-! Changing the metric and raising covectors along a family of initial data. -/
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

structure MetricJet (d : SmoothInitialData X) (D : ℝ → SmoothInitialData X)
    (A : Operator X) : Prop where
  zero : D 0 = d
  smooth : SmoothOp A
  symmetric : Dust.Symmetric d A
  change : ∀ V W : SpatialVectorField X, Regular V → Regular W →
    Jet (fun t => pair (D t) V W) (fun y => 2 * d.metric.inner y (A y (V y)) (W y))

namespace MetricJet
variable (H : MetricJet d D A)
include H

lemma raise (h : ∀ W : SpatialVectorField X, Regular W →
    ∀ x, Admits x (fun t => pair (D t) W (Y t))) : ∃ V, VectorJet Y V := by
  apply vector_exists
  intro o P i
  exact admit_column (D := D) (Y := Y) P
    (fun j k => (H.change _ _ (P.field_reg j) (P.field_reg k)).admits o)
    (fun j => h _ (P.field_reg j) o) i

lemma moving (hw : Regular W) (hy : VectorJet Y V) :
    Jet (fun t => pair (D t) W (Y t))
      (fun y => 𝑔 y (W y) (V y) + 2 * 𝑔 y (A y (W y)) (Y 0 y)) := by
  have h := hy.evaluate
    (p := fun t y => (D t).metric.inner y (W y))
    (q := fun y => (2:ℝ) • d.metric.inner y (A y (W y)))
    (fun _ hu => H.change _ _ hw hu)
  refine h.congr rfl ?_
  rw [H.zero]
  rfl

lemma raised (hw : Regular W) (hy : VectorJet Y V) :
    Jet (fun t => pair (D t) (Y t) W)
      (fun y => 𝑔 y (V y) (W y) + 2 * 𝑔 y (A y (Y 0 y)) (W y)) := by
  apply (H.moving hw hy).congr
  · funext t y
    exact (D t).metric.symm _ _ _
  funext y
  rw [d.metric.symm y (W y), H.symmetric]

lemma moving_both (hy : VectorJet Y V) (hz : VectorJet Z W) :
    Jet (fun t => pair (D t) (Y t) (Z t))
      (fun y => 𝑔 y (Y 0 y) (W y) +
        (𝑔 y (V y) (Z 0 y) + 2 * 𝑔 y (A y (Y 0 y)) (Z 0 y))) := by
  have h := hz.evaluate (p := fun t y => (D t).metric.inner y (Y t y))
    (q := fun y => d.metric.inner y (V y) + (2:ℝ) • d.metric.inner y (A y (Y 0 y)))
    (fun _ hu => H.raised hu hy)
  refine h.congr rfl ?_
  rw [H.zero]
  rfl

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
