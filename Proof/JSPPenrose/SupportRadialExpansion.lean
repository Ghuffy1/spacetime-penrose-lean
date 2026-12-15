import JSPPenrose.TraceReverseTest
import JSPPenrose.ExteriorRadialCovariant

/-! Outward level expansion of the radial barrier at points where the tensor vanishes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem grad_radial_ne {d : ℝ} (hd : 0 < d) (hx : 0 < ‖x‖) :
    grad (radial d) x ≠ 0 := by
  have he : direction x ≠ 0 := norm_ne_zero_iff.mp ((direction_norm hx).trans_ne one_ne_zero)
  have he' : (direction x).ofLp ≠ 0 := fun h => he (by ext i; exact congrFun h i)
  rw [grad_radial_axis _ hx]
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd.ne')
    (radial_pos _ hx).ne') hx.ne') he'

theorem tangent_radial_negative {d : ℝ} (hd : 0 < d) (hx : 0 < ‖x‖)
    (hg : (g x).PosDef) (hr : radialCondition d g x) :
    tensorTrace (tangentMatrix (g x)⁻¹ (grad (radial d) x) 0)
      (coordinateHessian g (radial d) x) < 0 := by
  let P := tangentMatrix (g x)⁻¹ (grad (radial d) x) 0
  let a := -d * radial (d+2) x * ‖x‖
  let t := (covSquare (g x)⁻¹ (grad (radial d) x) + 0)⁻¹ * a^2
  have ht : 0 ≤ t := mul_nonneg
    (inv_nonneg.mpr (add_nonneg (covSquare_nonneg hg.inv _) le_rfl)) (sq_nonneg _)
  have he : P = (g x)⁻¹ - t • axis (g x)⁻¹ (direction x) := by
    ext i j
    unfold P tangentMatrix t a
    simp only [grad_radial_axis _ hx,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,
      Matrix.mulVec_smul,axis,Pi.smul_apply,smul_eq_mul]
    ring
  let B := fun _ : SpatialPoint => P
  change (∑ i, ∑ j, B x i j * coordinateHessian g (radial d) x i j) < 0
  rw [← covL_eq,radial_covL _ _ _ hx,show B x = _ from he,radialForm_lin]
  exact mul_neg_of_pos_of_neg (mul_pos hd (radial_pos _ hx))
    (lt_of_le_of_lt (sub_le_self _ (mul_nonneg ht hr.2.le)) hr.1)

theorem positive_radial_expansion {d : ℝ} (hd : 0 < d) (hx : 0 < ‖x‖)
    (hg : (g x).PosDef) (hr : radialCondition d g x) {K : TensorField} (hk : K x = 0) (s : ℝ) :
    0 < levelTest g K s (fun z => -radial d z) x := by
  rw [levelTest_reverse (A:=g) (L:=K) EventuallyEq.rfl (by rw [hk,neg_zero]),neg_pos,
    levelTest,hk,smul_zero,tangentialValue,add_zero]
  have hz (m : CovariantTensor) : tensorTrace m 0 = 0 := by simp [tensorTrace]
  rw [hz,zero_add]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr
    (covSquare_pos hg.inv (grad_radial_ne hd hx)))) (tangent_radial_negative hd hx hg hr)

end JSPPenrose.FixedProfileJet.Exterior
