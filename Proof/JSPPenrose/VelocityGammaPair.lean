import JSPPenrose.VelocityGamma

/-! The variation formula for the Levi-Civita connection, including both contractions. -/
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

omit [T2Space X] in
lemma along_two (U : SpatialVectorField X) (hf : C∞ f) :
    along U (fun y => 2 * f y) x = 2 * δ f x (U x) := by
  have hc : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun _ : X => (2:ℝ)) x := mdifferentiableAt_const
  change δ ((fun _ : X => (2:ℝ)) * f) x (U x) = _
  rw [mvfderiv_mul hc ((hf x).mdifferentiableAt (by simp)),
    mvfderiv_const]
  simp

namespace MetricJet
include H

lemma compatibility_rate (hu : Regular U) (hv : Regular V) (hw : Regular W) :
    pair d (C U V) W x + pair d (C U W) V x =
      2 * 𝑔 x (P₁ V x (U x)) (W x) := by
  have he := H.derivative (x:=x) hu hv hw
  change along U (fun y => 2 * pair d (applyField A V) W y) x = _ at he
  rw [along_two U (pair_reg d (H.smooth _ hv) hw),dop_pair H.smooth H.symmetric hv hw,
    covariantDerivative_apply,covariantDerivative_apply] at he
  linarith only [he]

lemma formula (hu : Regular U) (hv : Regular V) (hw : Regular W) :
    𝑔 x (C U V x) (W x) =
      𝑔 x (P₁ V x (U x)) (W x) + 𝑔 x (P₁ U x (V x)) (W x) -
      𝑔 x (P₁ U x (W x)) (V x) := by
  change pair d (C U V) W x = _
  linarith only [H.compatibility_rate (x:=x) hu hv hw,H.compatibility_rate (x:=x) hv hu hw,
    H.compatibility_rate (x:=x) hw hu hv,H.opposite (x:=x) hu hv hw,
    H.opposite (x:=x) hu hw hv,H.opposite (x:=x) hv hw hu]

lemma diagonal (hu : Regular U) (hv : Regular V) :
    𝑔 x (C U V x) (U x) = 𝑔 x (P₁ U x (V x)) (U x) := by
  rw [H.formula hu hv hu,dop_symm H.smooth H.symmetric hv hu]
  ring

lemma repeated (hu : Regular U) (hw : Regular W) :
    𝑔 x (C U U x) (W x) = 2 * 𝑔 x (P₁ W x (U x)) (U x) -
      𝑔 x (P₁ U x (W x)) (U x) := by
  rw [H.formula hu hu hw,dop_symm H.smooth H.symmetric hu hw,two_mul]

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
