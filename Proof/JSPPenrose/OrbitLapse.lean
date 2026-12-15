import JSPPenrose.OrbitShift

/-! Logarithmic derivatives of the orbit lapse and the rank-one coefficient. -/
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


lemma norm_scale (x : X) : R.N x * scale R x = R.u x ^ 2 := by
  rw [scale,mul_div_cancel₀ _ (H.timelike x).ne']

lemma norm_a (x : X) : R.N x = R.u x ^ 2 * (1 - a R x (T R x)) := by
  rw [← norm_scale H,mul_assoc,length H,mul_one]

lemma dN (v : SpatialTangent x) : δ R.N x v = 2 * R.N x * f R x v := by
  rw [derivative_N,du H,dual H,shift_d H v,shift H,
    map_smul (d.metric.inner x),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    map_sub (d.metric.inner x),sub_apply,map_sub (d.metric.inner x),sub_apply,
    map_smul (d.metric.inner x),smul_apply,map_smul (d.metric.inner x),smul_apply,
    smul_eq_mul,smul_eq_mul,shape_pair,d.tensor_symmetric x v,f,add_apply,smul_apply,smul_eq_mul]
  change 2 * R.u x * (R.u x * (b R x v - d.secondFundamentalForm x (T R x) v)) -
    2 * (R.u x * (R.u x * (b R x v * a R x (T R x) - a R x v * j R x -
      d.secondFundamentalForm x (T R x) v))) = _
  linear_combination -2 * b R x v * norm_a H x - 2 * j R x * a R x v * norm_scale H x

lemma dL (v : SpatialTangent x) : δ (L R) x v = L R x * f R x v := by
  have he : L R * L R = R.N := funext (fun y => (sq _).symm.trans (L_sq H y))
  have h := dN H v
  have hs := (L_reg H x).mdifferentiableAt (by simp)
  rw [← he,mvfderiv_mul hs hs,add_apply,smul_apply,smul_eq_mul,Pi.mul_apply] at h
  apply mul_left_cancel₀ (L_pos H x).ne'
  linarith only [h]

lemma dscale (v : SpatialTangent x) :
    δ (scale R) x v = 2 * scale R x * (c R x v - f R x v) := by
  have he : R.N * scale R = R.u * R.u :=
    funext fun y => (norm_scale H y).trans (sq _)
  have h := congrArg (fun z => δ z x v) he
  have hu := (R.lapse x).mdifferentiableAt (by simp)
  rw [mvfderiv_mul ((R.regular x).mdifferentiableAt (by simp))
    ((scale_reg H x).mdifferentiableAt (by simp)),mvfderiv_mul hu hu] at h
  simp only [add_apply,smul_apply,smul_eq_mul,du H,dN H] at h
  apply mul_left_cancel₀ (H.timelike x).ne'
  linear_combination h - 2 * c R x v * norm_scale H x

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
