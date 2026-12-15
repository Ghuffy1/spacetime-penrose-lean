import JSPPenrose.OrbitContractions

/-! Cancellation of the rank-one and quadratic connection terms against the stationary equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


def P (R : Potentials d) (x : X) (v w : SpatialTangent x) :=
  -2 * scale R x ^ 2 * j R x ^ 2 * a R x v * a R x w -
  scale R x * j R x * (b R x v * a R x w + a R x v * b R x w) -
  scale R x * (d.secondFundamentalForm x (F R x) v * a R x w +
    a R x v * d.secondFundamentalForm x (F R x) w)

variable (H : Timelike R)
include H

lemma B_action (hv : FieldAt V x) (hw : FieldAt W x) :
    δ (B R V W) x (F R x) = P R x (V x) (W x) +
      scale R x * a R x (W x) * a R x (d.connection V x (F R x)) +
      scale R x * a R x (V x) * a R x (d.connection W x (F R x)) := by
  have he : a R x (F R x) = j R x := d.metric.symm x _ _
  rw [B_derivative H hv hw,dual H,scaled_pair H,scaled_pair H,P,f,add_apply,smul_apply,smul_eq_mul,he]
  ring

lemma cancel (v w : SpatialTangent x) :
    d.ricciValue x w v - d.hessianTensor R.u x w v / R.u x -
      d.secondFundamentalDerivative x (T R x) v w + tau d x * d.secondFundamentalForm x v w -
      P R x v w - tr ((D R x w).comp (D R x v)) +
      c R x v * c R x w - f R x v * f R x w = 0 := by
  have h := vacuum H w v
  rw [d.tensor_symmetric x w v,d.secondFundamentalDerivative_symmetric x _ w v] at h
  rw [h,trace_both,dual H,dual H,f]
  simp only [add_apply,smul_apply,smul_eq_mul,P]
  linear_combination (a R x v * d.secondFundamentalForm x (F R x) w +
    a R x w * d.secondFundamentalForm x (F R x) v) * length H x

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
