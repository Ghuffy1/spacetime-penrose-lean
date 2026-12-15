import JSPPenrose.ExteriorRadialScale
import JSPPenrose.ExteriorLinearCalculus

/-! The exact Hessian of the inverse radial power, keeping the radial direction separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def direction (x : SpatialPoint) := ‖x‖⁻¹ • x

variable {x : SpatialPoint}

theorem direction_norm (hx : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']

theorem direction_component (i : SpatialIndex) :
    direction x i = x i / ‖x‖ := by
  change ‖x‖⁻¹ * x i = _
  rw [div_eq_inv_mul]

theorem radial_smooth (d : ℝ) (hx : 0 < ‖x‖) : ContDiffAt ℝ 2 (radial d) x :=
  (Real.contDiffAt_rpow_const_of_ne hx.ne').comp _ (contDiffAt_norm ℝ (norm_pos_iff.mp hx))

theorem grad_radial (d : ℝ) (hx : 0 < ‖x‖) (j : SpatialIndex) :
    partialD j (radial d) x = -d * (x j * radial (d+2) x) := by
  have hnorm : DifferentiableAt ℝ (fun y : SpatialPoint => ‖y‖) x :=
    (contDiffAt_norm ℝ (norm_pos_iff.mp hx) : ContDiffAt ℝ 1 _ x).differentiableAt one_ne_zero
  have h := hnorm.hasFDerivAt.rpow_const (p:=-d) (Or.inl hx.ne')
  change fderiv ℝ (fun y : SpatialPoint => ‖y‖^(-d)) x (spatialDirection j) = _
  rw [h.fderiv,smul_apply,smul_eq_mul]
  change -d * ‖x‖^(-d-1) * partialDerivative j (fun y : SpatialPoint => ‖y‖) x = _
  rw [partialDerivative_norm (norm_pos_iff.mp hx),radial,show -(d+2) = -d-1-1 by ring,
    Real.rpow_sub_one hx.ne' (-d-1)]
  ring

theorem hess_radial (d : ℝ) (hx : 0 < ‖x‖) (i j : SpatialIndex) :
    hess (radial d) x i j = d * radial (d+2) x *
      ((d+2) * direction x i * direction x j - (1 : CovariantTensor) i j) := by
  have ev : partialD j (radial d) =ᶠ[𝓝 x]
      fun y : SpatialPoint => -d * (y j * radial (d+2) y) :=
    (continuous_norm.continuousAt.eventually_const_lt hx).mono fun _ h => grad_radial d h j
  have proj : DifferentiableAt ℝ (fun y : SpatialPoint => y j) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt (x:=x)
  have hd := (radial_smooth (d+2) hx).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ (fun y : SpatialPoint => y j * radial (d+2) y) x := proj.mul hd
  have hq : partialD i (fun y : SpatialPoint => y j) x = (1 : CovariantTensor) i j := by
    rw [← (show partialDerivative j quadraticRadius = (fun y : SpatialPoint => y j)
      from funext (quadraticRadius_partial j))]
    exact quadraticRadius_second_partial i j x
  have he : radial (d+2+2) x = radial (d+2) x / ‖x‖^2 := by
    rw [radial,radial,show -(d+2+2) = -(d+2)-2 by ring,Real.rpow_sub hx,Real.rpow_two]
  unfold hess
  rw [grad_congr ev,grad_const_mul hp,grad_mul proj hd,hq,grad_radial _ hx,he,
    direction_component,direction_component]
  ring

end JSPPenrose.FixedProfileJet.Exterior
