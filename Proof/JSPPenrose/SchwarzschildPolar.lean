import JSPPenrose.HorizonKruskal

/-! Polar form of the induced metric on the original interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


namespace Static.Isotropic
open SchwarzschildGraph
variable (C : P.Isotropic m) {y : SpatialPoint} {p : M}

lemma radial_pair (hm : 0 < m) (x : M) (v : SpatialTangent x) :
    inner ℝ (C.angle x) (push C.chart x v) =
      mvfderiv (I := 𝓡∂ 3) (P.radius m) x v := by
  have hx := P.X_pair m x v
  have h0 := P.isotropic_metric hm x (P.X m x) v
  rw [C.metric,C.radial,hx] at h0
  have hr := radius_pos (P := P) hm x
  have he := mul_left_cancel₀ (by positivity : (1 + m / (2 * P.radius m x))^4 ≠ 0) h0
  rw [C.push_dilation hm] at he
  rw [angle,real_inner_smul_left,he,inv_mul_cancel_left₀ hr.ne']

lemma polar_square (hm : 0 < m) (x : M) (v : SpatialTangent x) :
    ‖push C.chart x v‖ ^ 2 = P.radius m x ^ 2 *
      ‖mvfderiv (I := 𝓡∂ 3) C.angle x v‖ ^ 2 +
      (mvfderiv (I := 𝓡∂ 3) (P.radius m) x v)^2 := by
  have h := mvfderiv_fun_smul ((P.radius_smooth m x).mdifferentiableAt (by simp))
    ((C.angle_smooth hm x).mdifferentiableAt (by simp))
  rw [C.multiply hm] at h
  have hj := DFunLike.congr_fun h v
  rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at hj
  have he : push C.chart x v = P.radius m x • mvfderiv (I := 𝓡∂ 3) C.angle x v +
      mvfderiv (I := 𝓡∂ 3) (P.radius m) x v • C.angle x := hj
  have ha := congrArg (fun w => ‖w‖^2) (eq_sub_of_add_eq he.symm)
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,
    real_inner_smul_right,C.unit hm] at ha
  rw [real_inner_comm, C.radial_pair hm] at ha
  linarith

lemma spatial_polar (hm : 0 < m) (x : M) (v : SpatialTangent x) :
    P.h.metric.inner x v v =
      16*m^2/(1-P.s x)^4 * (mvfderiv (I := 𝓡∂ 3) P.L x v)^2 +
      radiusOfNorm m (P.s x)^2 * ‖mvfderiv (I := 𝓡∂ 3) C.angle x v‖^2 := by
  have hr := radius_pos (P := P) hm x
  have hφ : 1 + m / (2 * P.radius m x) = 2 / (1 + P.L x) := by
    have hp := sub_pos.mpr (P.below x)
    have hn := P.positive x
    change 1 + m / (2 * (m/2*(1+P.L x)/(1-P.L x))) = _
    field_simp
    ring
  rw [C.metric,C.radial,hφ,real_inner_self_eq_norm_sq,C.polar_square hm,P.radius_derivative]
  have ht := sub_pos.mpr (P.below x)
  have hi : 0 < 1 + P.L x := by linarith [P.positive x]
  have hs : 1 - P.s x = (1 - P.L x) * (1 + P.L x) := by rw [Static.s]; ring
  rw [radiusOfNorm,hs]
  simp only [Static.radius,Static.rad,Function.comp_apply]
  field_simp
  ring

namespace Realization
variable {S : Slice P} {C} (F : Realization S C)

lemma initial_polar (hm : 0 < m) (x : M) (v : SpatialTangent x) :
    S.g.metric.inner x v v =
      16*m^2/(1-P.s x)^4 * (mvfderiv (I := 𝓡∂ 3) P.L x v)^2 -
      P.s x * (mvfderiv (I := 𝓡∂ 3) F.H₀ x v)^2 +
      radiusOfNorm m (P.s x)^2 * ‖mvfderiv (I := 𝓡∂ 3) C.angle x v‖^2 := by
  have he := C.spatial_polar hm x v
  rw [S.quotient] at he
  rw [F.time_differential]
  have hs := (P.bounds x).1
  have hn : P.s x * (-(P.s x)⁻¹ * S.g.metric.inner x (S.X x) v)^2 =
      S.g.metric.inner x (S.X x) v * S.g.metric.inner x (S.X x) v / P.s x := by
    field_simp
  rw [hn]
  linarith only [he]

end Realization
end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
