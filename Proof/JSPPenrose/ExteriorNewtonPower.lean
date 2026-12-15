import JSPPenrose.ExteriorRadialTrace
import JSPPenrose.ExteriorMax

/-! A corrected Newton potential whose leading strict trace has a tunable order between three and four. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def newton (σ : ℝ) (x : SpatialPoint) := 2 * radial 1 x + (-1) * radial (1+σ) x

theorem newton_range {σ : ℝ} (hσ : 0 < σ) {x : SpatialPoint} (hx : 1 ≤ ‖x‖) :
    radial 1 x ≤ newton σ x ∧ newton σ x ≤ 2 * radial 1 x := by
  have h : radial (1+σ) x ≤ radial 1 x :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hp := radial_pos (1+σ) (zero_lt_one.trans_le hx)
  unfold newton
  constructor <;> linarith only [h,hp]

theorem newton_smooth (σ : ℝ) {x : SpatialPoint} (hx : 0 < ‖x‖) :
    ContDiffAt ℝ 2 (newton σ) x :=
  (contDiffAt_const.mul (radial_smooth 1 hx)).add
    (contDiffAt_const.mul (radial_smooth (1+σ) hx))

theorem trace_diff (B : CovariantTensor) (v : SpatialPoint) (a : ℝ) (hv : ‖v‖ = 1) :
    radialTrace 1 (a • (B-1)) v = a * radialTrace 1 B v := by
  have h := radialTrace_flat 1 hv
  rw [sub_self] at h
  conv_rhs => rw [← sub_zero (radialTrace 1 B v),← h]
  simp only [radialTrace,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
    ← Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,sub_mul]

def adjustedTrace (σ : ℝ) (B : CovariantTensor) (x : SpatialPoint) :=
  2 * radialTrace 1 (‖x‖^σ • (B-1)) (direction x) -
    (1+σ) * radialTrace (1+σ) B (direction x)

theorem newton_trace (σ : ℝ) (A : TensorField) {x : SpatialPoint} (hx : 0 < ‖x‖) :
    L A (newton σ) x = adjustedTrace σ (A x) x * radial (3+σ) x := by
  have h : ContDiffAt ℝ 2 (fun y => 2 * radial 1 y) x :=
    contDiffAt_const.mul (radial_smooth 1 hx)
  have k : ContDiffAt ℝ 2 (fun y => (-1) * radial (1+σ) y) x :=
    contDiffAt_const.mul (radial_smooth _ hx)
  have he : ‖x‖^σ * radial (3+σ) x = radial (1+2) x := by
    rw [radial,radial,← Real.rpow_add hx,show σ + -(3+σ) = -(1+2) by ring]
  unfold newton adjustedTrace
  rw [L_add A h k,L_const_mul A (radial_smooth 1 hx),
    L_const_mul A (radial_smooth (1+σ) hx),radial_contraction _ _ hx,radial_contraction _ _ hx,
    trace_diff _ _ _ (direction_norm hx),← he,show 1+σ+2 = 3+σ by ring]
  ring

end JSPPenrose.FixedProfileJet.Exterior
