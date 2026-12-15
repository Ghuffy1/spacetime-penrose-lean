import JSPPenrose.VelocityAssembly

/-! Evaluating a moving covector on a moving vector, including directional derivatives. -/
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

abbrev Form (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :=
  ∀ y : X, SpatialTangent y →L[ℝ] ℝ

variable {p : ℝ → Form X} {q : Form X}

lemma VectorJet.evaluate (h : VectorJet Y V)
    (hp : ∀ W, Regular W → Jet (fun t y => p t y (W y)) (fun y => q y (W y))) :
    Jet (fun t y => p t y (Y t y)) (fun y => p 0 y (V y) + q y (Y 0 y)) := by
  intro x n
  obtain ⟨P⟩ := Local.window x
  have hk := Jet.sum Finset.univ (fun i =>
    (h.column P i).mul (hp (P.field i) (P.field_reg i)))
  apply (hk x n).local_eq
  · filter_upwards [P.near] with y hy t using fixed_lift P hy (Y t) (p t y)
  filter_upwards [P.near] with y hy
  rw [Finset.sum_add_distrib,fixed_lift P hy V (p 0 y),fixed_lift P hy (Y 0) (q y)]

lemma VectorJet.transport (h : VectorJet Y V) (hf : Jet F a) :
    Jet (fun t => along (Y t) (F t)) (fun y => along V (F 0) y + along (Y 0) a y) :=
  h.evaluate (p := fun t y => δ (F t) y) (q := fun y => δ a y)
    (fun _ hw => hf.diff hw)

lemma VectorJet.pair (h : VectorJet Y V) (d : SmoothInitialData X) (hw : Regular W) :
    Jet (fun t => Twist.pair d W (Y t)) (Twist.pair d W V) := by
  have he := h.evaluate (p := fun _ y => d.metric.inner y (W y)) (q := 0)
    (fun _ hu => Jet.fixed (pair_reg d hw hu))
  exact he.congr rfl (by funext y; exact add_zero _)

lemma VectorJet.reverse (h : VectorJet Y V) (d : SmoothInitialData X) (hw : Regular W) :
    Jet (fun t => Twist.pair d (Y t) W) (Twist.pair d V W) :=
  (h.pair d hw).congr
    (by funext t y; exact d.metric.symm _ _ _)
    (by funext y; exact d.metric.symm _ _ _)

lemma VectorJet.both (h : VectorJet Y V) (k : VectorJet Z W) (d : SmoothInitialData X) :
    Jet (fun t => Twist.pair d (Y t) (Z t))
      (fun y => d.metric.inner y (Y 0 y) (W y) + d.metric.inner y (V y) (Z 0 y)) :=
  k.evaluate (p := fun t y => d.metric.inner y (Y t y))
    (q := fun y => d.metric.inner y (V y)) fun _ hu => h.reverse d hu

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
