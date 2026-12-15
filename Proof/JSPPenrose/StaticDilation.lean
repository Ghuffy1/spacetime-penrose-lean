import JSPPenrose.StaticRadius

/-! The radial field scales the isotropic radius and differentiates to the identity for the conformal metric. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M) {m : ℝ}

open ContinuousLinearMap

structure Calibrated (m : ℝ) : Prop where
  mass : 0 < m
  endpoints : Endpoints P.region ((1 / (4*m))^2)
  speed : ∀ x, P.W x = (1 / (4*m))^2 * P.d x ^ 4

lemma coeff_speed (h : P.Calibrated m) (x : M) : P.coeff m x * P.W x = P.d x / 2 := by
  have hm := h.mass
  rw [h.speed]
  change 8*m^2/P.d x^3 * _ = _
  field_simp [(P.d_pos x).ne']
  ring

lemma L_X (h : P.Calibrated m) (x : M) :
    mvfderiv (I := 𝓡∂ 3) P.L x (P.X m x) = P.d x / 2 := by
  change mvfderiv (I := 𝓡∂ 3) P.L x (P.coeff m x • P.h.gradient P.L x) = _
  rw [map_smul, smul_eq_mul, P.L_self, P.coeff_speed h]

lemma radius_X (h : P.Calibrated m) (x : M) :
    mvfderiv (I := 𝓡∂ 3) (P.radius m) x (P.X m x) = P.radius m x := by
  rw [P.radius_derivative,P.L_X h]
  have hp := sub_pos.mpr (P.below x)
  simp only [radius,rad,d,s,Function.comp_apply]
  field_simp
  ring

lemma X_pair (m : ℝ) (x : M) (v : SpatialTangent x) :
    P.flat.metric.inner x (P.X m x) v = P.radius m x *
      mvfderiv (I := 𝓡∂ 3) (P.radius m) x v := by
  rw [P.flat_metric, P.radius_derivative, P.L_deriv]
  change _ * (P.h.metric.inner x (P.coeff m x • P.V x) v) = _
  rw [map_smul, smul_apply, smul_eq_mul]
  have hp := sub_pos.mpr (P.below x)
  have hd : 0 < 1-P.L x^2 := P.d_pos x
  simp only [scale,radius,rad,coeff,dilation,Function.comp_apply]
  field_simp [hd.ne']
  ring

lemma X_length (h : P.Calibrated m) (x : M) :
    P.flat.metric.inner x (P.X m x) (P.X m x) = P.radius m x ^ 2 := by
  rw [P.X_pair, P.radius_X h, sq]

lemma scale_gradient (x : M) : P.h.gradient P.scale x = (1/2:ℝ) • P.V x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change P.h.metric.inner x (P.h.gradient P.scale x) w = P.h.metric.inner x ((1/2:ℝ) • P.V x) w
  rw [P.h.gradient_pairing,P.scale_derivative,P.L_deriv,map_smul,smul_apply,smul_eq_mul]

lemma X_connection [SigmaCompactSpace M] (h : P.Calibrated m) (x : M) (v : SpatialTangent x) :
    P.h.connection (P.X m) x v = P.L x • v := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨P.h.metric.toRiemannianMetric⟩
  have hv : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (P.V y)) x :=
    (P.h.gradient_smooth (P.regular x)).mdifferentiableAt (by simp)
  apply ext_inner_right ℝ
  intro w
  change P.h.metric.inner x (P.h.connection (P.coeff m • P.V) x v) w =
    P.h.metric.inner x (P.L x • v) w
  rw [P.h.connection.isCovariantDerivativeOnUniv.leibniz hv
    ((P.coeff_smooth m x).mdifferentiableAt (by simp))]
  simp only [add_apply,smul_apply,smulRight_apply,map_add,map_smul,smul_eq_mul]
  change P.coeff m x * P.h.hessianTensor P.L x v w +
    mvfderiv (I := 𝓡∂ 3) (P.coeff m) x v * P.h.metric.inner x (P.V x) w = _
  rw [P.hessian h.endpoints, P.coeff_derivative, P.L_deriv, P.L_deriv]
  calc
    _ = (2 * P.L x / P.d x) * (P.coeff m x * P.W x) * P.h.metric.inner x v w := by ring
    _ = _ := by rw [P.coeff_speed h]; field_simp [(P.d_pos x).ne']

lemma dilation_identity [SigmaCompactSpace M] (h : P.Calibrated m) (x : M) (v : SpatialTangent x) :
    P.flat.connection (P.X m) x v = v := by
  rw [flat,P.h.conformal_connection_apply _ _ _ ((P.X_smooth m x).mdifferentiableAt (by simp)),
    P.X_connection h,P.scale_derivative,P.scale_derivative,P.L_X h,P.L_deriv,
    P.scale_gradient,P.h.metric.symm x v (P.X m x)]
  have he : P.h.metric.inner x (P.X m x) v = P.coeff m x * P.h.metric.inner x (P.V x) v := by
    change P.h.metric.inner x (P.coeff m x • P.V x) v = _
    rw [map_smul,smul_apply,smul_eq_mul]
  rw [he]
  have heq : 2 * (P.scale x)⁻¹ * (1/2 * (P.d x / 2)) = 1 - P.L x := by
    have ht : 0 < 1+P.L x := by linarith [P.positive x]
    unfold scale d s
    field_simp
    ring
  change P.L x • v + (2 * (P.scale x)⁻¹) •
    ((1/2 * P.h.metric.inner x (P.V x) v) • (P.coeff m x • P.V x) +
      (1/2 * (P.d x / 2)) • v - (P.coeff m x * P.h.metric.inner x (P.V x) v) •
        ((1/2 : ℝ) • P.V x)) = v
  calc
    _ = P.L x • v + (2 * (P.scale x)⁻¹ * (1/2 * (P.d x / 2))) • v := by module
    _ = _ := by rw [heq, ← add_smul, show P.L x + (1 - P.L x) = 1 by ring, one_smul]

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
