import JSPPenrose.VelocityCovariant

/-! Symmetry and linearized metric compatibility of the connection velocity. -/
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

def gamma (D : ℝ → SmoothInitialData X) (U V : SpatialVectorField X) :
    SpatialVectorField X :=
  Classical.epsilon fun C => VectorJet (fun t => (D t).covariantDerivative U V) C

namespace MetricJet
include H

lemma connection (hu : Regular U) (hv : Regular V) :
    VectorJet (fun t => (D t).covariantDerivative U V) (gamma D U V) :=
  Classical.epsilon_spec (H.covariant hu hv)

lemma connection_reg (hu : Regular U) (hv : Regular V) : Regular (gamma D U V) :=
  (H.connection hu hv).reg

lemma opposite (hu : Regular U) (hv : Regular V) (hw : Regular W) :
    pair d (gamma D U V) W x = pair d (gamma D V U) W x := by
  have h := ((H.connection hu hv).reverse d hw).sub ((H.connection hv hu).reverse d hw)
  have he : (fun t y => pair d ((D t).covariantDerivative U V) W y -
      pair d ((D t).covariantDerivative V U) W y) =
      (fun _ : ℝ => pair d (Lb U V) W) := by
    funext t y
    change 𝑔 y ((D t).connection V y (U y)) (W y) -
      𝑔 y ((D t).connection U y (V y)) (W y) = _
    rw [← sub_apply,← map_sub,(D t).connection_torsion_free
      ((hu y).mdifferentiableAt (by simp)) ((hv y).mdifferentiableAt (by simp))]
    rfl
  exact sub_eq_zero.mp (congrFun
    ((h.congr he rfl).unique (Jet.fixed (pair_reg d (bracket hu hv) hw))) x)

lemma derivative (hu : Regular U) (hv : Regular V) (hw : Regular W) :
    along U (fun y => 2 * 𝑔 y (A y (V y)) (W y)) x =
      (pair d (gamma D U V) W x + 2 * 𝑔 x (A x (∇ U V x)) (W x)) +
      (pair d (gamma D U W) V x + 2 * 𝑔 x (A x (∇ U W x)) (V x)) := by
  have he := ((H.change _ _ hv hw).diff hu).congr
    (G := fun t y => pair (D t) ((D t).covariantDerivative U V) W y +
      pair (D t) ((D t).covariantDerivative U W) V y)
    (funext fun t => funext fun _ => compatibility (D t) U hv hw) rfl
  have h := congrFun (he.unique
    ((H.raised hw (H.connection hu hv)).add (H.raised hv (H.connection hu hw)))) x
  rw [H.zero] at h
  exact h

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
