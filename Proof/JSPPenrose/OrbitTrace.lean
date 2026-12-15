import JSPPenrose.OrbitShift

/-! Weighted traces and the vacuum relation for the second derivatives of the physical lapse. -/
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


variable (H : Timelike R)
include H


lemma div_T (x : X) : d.vectorDivergence (T R) x + c R x (T R x) = -tau d x := by
  have hh : R.Y = R.u • T R := funext (shift H)
  have h := H.trace x
  rw [hh,d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp))
    ((T_reg H x).mdifferentiableAt (by simp)),du H] at h
  apply mul_left_cancel₀ (H.positive x).ne'
  linarith only [h]

lemma div_F (x : X) : d.vectorDivergence (F R) x + c R x (F R x) = 0 := by
  have hh : electric R = R.u • F R := funext (force H)
  have h := H.balance x
  rw [hh,d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp))
    ((F_reg H x).mdifferentiableAt (by simp)),du H] at h
  apply mul_left_cancel₀ (H.positive x).ne'
  linarith only [h]

omit H in
lemma K_square (v w : SpatialTangent x) :
    d.secondFundamentalForm x v (shape d x w) =
      d.secondFundamentalForm x (shape d x v) w := by
  rw [d.tensor_symmetric _ _ w,← shape_pair,← shape_pair,d.metric.symm]

lemma vacuum (v w : SpatialTangent x) :
    d.ricciValue x v w - d.hessianTensor R.u x v w / R.u x -
      d.secondFundamentalDerivative x (T R x) v w + tau d x * d.secondFundamentalForm x v w =
      b R x v * d.secondFundamentalForm x (T R x) w -
        a R x v * d.secondFundamentalForm x (F R x) w +
      b R x w * d.secondFundamentalForm x (T R x) v -
        a R x w * d.secondFundamentalForm x (F R x) v := by
  have h := H.second x v w
  rw [shift H,shift_d H v,shift_d H w] at h
  simp only [map_smul,smul_apply,smul_eq_mul,map_sub,sub_apply,
    d.secondFundamentalDerivative_smul_direction,K_square,d.tensor_symmetric x v (T R x),d.tensor_symmetric x v (F R x)] at h
  apply mul_right_cancel₀ (H.positive x).ne'
  rw [add_mul,sub_mul,sub_mul,div_mul_cancel₀ _ (H.positive x).ne']
  linarith only [h]

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
