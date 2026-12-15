import JSPPenrose.VelocityComposition

/-! The trace product of two connection fields has zero velocity when both vanish at the base point. -/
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

lemma annihilate (hu : Regular U) (hv : Regular V) (hw : Regular W) (hz : U x = 0) :
    𝑔 x (C U V x) (W x) = 0 := by
  apply ((H.connection hu hv).reverse d hw).value
  intro t
  change 𝑔 x ((D t).connection V x (U x)) (W x) = 0
  rw [hz,map_zero,map_zero,zero_apply]

lemma connection_op (hv : Regular V) :
    OperatorJet (fun t => (D t).connection V) (fun U => C U V) :=
  fun _ hu => H.connection hu hv

lemma quadratic (hv : Regular V) (hw : Regular W) :
    ∃ a, Jet (fun t y => tr (((D t).connection V y).comp ((D t).connection W y))) a ∧
      ∀ x, Flat d x V → Flat d x W → a x = 0 := by
  have hk := (H.connection_op hv).comp (H.connection_op hw)
  obtain ⟨a,ha⟩ := hk.trace_exists d
  refine ⟨a,ha,?_⟩
  intro x hx hy
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,E,_⟩ := Parallel.frame d x (stdOrthonormalBasis ℝ (SpatialTangent x))
  rw [hk.trace_rate E ha]
  apply Finset.sum_eq_zero
  intro i _
  have hreg := cov (D 0) (E.flat i).reg hw
  have hz : (D 0).covariantDerivative (B i) W x = 0 := by
    rw [H.zero,covariantDerivative_apply,hy.jet,zero_apply]
  have he := H.annihilate hreg hv (E.flat i).reg hz
  change 𝑔 x ((D 0).connection V x (C (B i) W x) +
    C ((D 0).covariantDerivative (B i) W) V x) (B i x) = 0
  rw [map_add,add_apply,he,H.zero,hx.jet,zero_apply,map_zero,zero_apply,zero_add]

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
