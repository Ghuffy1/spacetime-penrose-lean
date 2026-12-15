import JSPPenrose.OrbitFields

/-! First derivatives of the shift and the scaled shift obtained from vanishing twist. -/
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


lemma rotated (v : SpatialTangent x) :
    rotation R x v = R.u x • (b R x v • T R x - a R x v • F R x) := by
  have hh := H.twist x v
  unfold q at hh
  rw [force H,shift H,map_smul (d.metric.inner x),smul_apply,smul_eq_mul,
    map_smul (d.metric.inner x),smul_apply,smul_eq_mul,sub_eq_zero] at hh
  apply (smul_right_injective (SpatialTangent x) (H.positive x).ne')
  dsimp only
  rw [← hh,b,a,smul_sub,smul_sub,mul_smul,mul_smul,
    smul_comm (d.metric.inner x (F R x) v) (R.u x),
    smul_comm (d.metric.inner x (T R x) v) (R.u x)]

lemma shift_d (v : SpatialTangent x) :
    d.connection R.Y x v =
      R.u x • (b R x v • T R x - a R x v • F R x - shape d x v) := by
  have h := rotated H v
  rw [rotation,add_apply,smul_apply] at h
  rw [smul_sub,← h,add_sub_cancel_right]

lemma du (v : SpatialTangent x) : δ R.u x v = R.u x * c R x v := by
  rw [c,smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (H.positive x).ne']

lemma scaled_shift (v : SpatialTangent x) :
    d.connection (T R) x v =
      d.secondFundamentalForm x (T R x) v • T R x - a R x v • F R x - shape d x v := by
  have he : R.Y = R.u • T R := funext (shift H)
  have h := shift_d H v
  rw [he,d.connection.isCovariantDerivativeOnUniv.leibniz
    ((T_reg H x).mdifferentiableAt (by simp)) ((R.lapse x).mdifferentiableAt (by simp)),
    add_apply,smul_apply,smulRight_apply,du H,mul_smul,dual H,sub_smul,smul_sub] at h
  apply smul_right_injective (SpatialTangent x) (H.positive x).ne'
  dsimp only
  rw [smul_sub,smul_sub]
  simp only [smul_sub] at h
  rw [eq_sub_of_add_eq h]
  abel

lemma scaled_pair (v w : SpatialTangent x) :
    d.metric.inner x (d.connection (T R) x v) w =
      d.secondFundamentalForm x (T R x) v * a R x w -
        a R x v * b R x w - d.secondFundamentalForm x v w := by
  simp only [scaled_shift H,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,shape_pair,a,b]

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
