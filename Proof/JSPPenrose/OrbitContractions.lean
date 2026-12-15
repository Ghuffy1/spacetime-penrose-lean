import JSPPenrose.OrbitDifference

/-! Trace of the change tensor and its composition with an arbitrary endomorphism. -/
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


omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma trace_add (U V : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (U + V) = tr U + tr V :=
  map_add (LinearMap.trace ℝ (SpatialTangent x)) U.toLinearMap V.toLinearMap

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma trace_flip (U V : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (U.comp V) = tr (V.comp U) :=
  LinearMap.trace_comp_comm' V.toLinearMap U.toLinearMap

lemma trace_action (R : Potentials d) (v : SpatialTangent x)
    (P : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr ((D R x v).comp P) =
      -d.secondFundamentalForm x v (P (T R x)) -
      scale R x * a R x v * a R x (P (F R x)) := by
  let K := (d.secondFundamentalForm x v).toLinearMap.comp P.toLinearMap
  let α := (a R x).toLinearMap.comp P.toLinearMap
  change LinearMap.trace ℝ (SpatialTangent x) (-(K.smulRight (T R x)) -
    (scale R x * a R x v) • α.smulRight (F R x)) = _
  rw [map_sub,map_neg,map_smul,LinearMap.trace_smulRight,LinearMap.trace_smulRight,smul_eq_mul]
  rfl

variable (H : Timelike R)
include H

lemma trace_change (v : SpatialTangent x) :
    tr (D R x v) = c R x v - f R x v := by
  have hh := trace_action R v (ContinuousLinearMap.id ℝ (SpatialTangent x))
  have he : a R x (F R x) = j R x := d.metric.symm x _ _
  rw [comp_id,id_apply,id_apply,d.tensor_symmetric x v,he] at hh
  rw [hh,dual H,f,add_apply,smul_apply,smul_eq_mul]
  ring

omit H in
lemma trace_both (v w : SpatialTangent x) :
    tr ((D R x w).comp (D R x v)) =
      d.secondFundamentalForm x (T R x) v * d.secondFundamentalForm x (T R x) w +
      scale R x * a R x (T R x) *
        (a R x v * d.secondFundamentalForm x (F R x) w +
         a R x w * d.secondFundamentalForm x (F R x) v) +
      scale R x ^ 2 * a R x v * a R x w * j R x ^ 2 := by
  have he : a R x (F R x) = j R x := d.metric.symm x _ _
  rw [trace_action,D_eval,D_eval R v (F R x)]
  simp only [map_sub,map_neg,map_smul,smul_eq_mul,he,
    d.tensor_symmetric x w (T R x),d.tensor_symmetric x v (T R x),
    d.tensor_symmetric x w (F R x),d.tensor_symmetric x v (F R x)]
  ring

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
