import JSPPenrose.OrbitMetric

/-! The symmetric change tensor and the scalar rank-one part of the metric. -/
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


def D (R : Potentials d) (x : X) (v : SpatialTangent x) :
    SpatialTangent x →L[ℝ] SpatialTangent x :=
  -(d.secondFundamentalForm x v).smulRight (T R x) -
    (scale R x * a R x v) • (a R x).smulRight (F R x)

def B (R : Potentials d) (V W : SpatialVectorField X) (x : X) :=
  scale R x * a R x (V x) * a R x (W x)

lemma D_eval (R : Potentials d) (v w : SpatialTangent x) :
    D R x v w = -(d.secondFundamentalForm x v w • T R x) -
      (scale R x * a R x v * a R x w) • F R x := by
  rw [D,sub_apply,neg_apply,smul_apply,smulRight_apply,smulRight_apply,mul_smul _ _ (F R x)]

lemma D_symm (R : Potentials d) (v w : SpatialTangent x) : D R x v w = D R x w v := by
  rw [D_eval,D_eval,d.tensor_symmetric x v,mul_right_comm (scale R x)]

variable (H : Timelike R)
include H

lemma D_pair (v w z : SpatialTangent x) :
    (metric H).metric.inner x (D R x v w) z =
      -(d.secondFundamentalForm x v w * (scale R x * a R x z)) -
      scale R x * a R x v * a R x w * f R x z := by
  simp only [D_eval,map_sub,sub_apply,map_neg,neg_apply,map_smul,smul_apply,smul_eq_mul,
    shift_pair H,force_pair H]

lemma B_reg (hv : SmoothFieldAt V x) (hw : SmoothFieldAt W x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (B R V W) x :=
  ((scale_reg H x).mul (pair_local d (T_reg H x) hv)).mul (pair_local d (T_reg H x) hw)

lemma B_derivative (hv : SmoothFieldAt V x) (hw : SmoothFieldAt W x) (v : SpatialTangent x) :
    δ (B R V W) x v =
      2 * scale R x * (c R x v - f R x v) * a R x (V x) * a R x (W x) +
      scale R x * (d.metric.inner x (d.connection (T R) x v) (V x) +
        a R x (d.connection V x v)) * a R x (W x) +
      scale R x * a R x (V x) * (d.metric.inner x (d.connection (T R) x v) (W x) +
        a R x (d.connection W x v)) := by
  have ht := (scale_reg H x).mdifferentiableAt (by simp)
  have hu := (pair_local d (T_reg H x) hv).mdifferentiableAt (by simp)
  have hz := (pair_local d (T_reg H x) hw).mdifferentiableAt (by simp)
  change δ (scale R * pair d (T R) V * pair d (T R) W) x v = _
  rw [mvfderiv_mul (ht.mul hu) hz,mvfderiv_mul ht hu]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply,dscale H,
    derivative_local (T_reg H x) hv,derivative_local (T_reg H x) hw]
  unfold pair a
  ring

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
