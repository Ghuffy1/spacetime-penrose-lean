import JSPPenrose.ExteriorMax
import JSPPenrose.ExteriorRadialTrace
import JSPPenrose.ExteriorStateDerivative

/-! Covariant traces, their order at contact and the homogeneous equation for the scaled trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

def covL (A g : TensorField) (f : SpatialPoint → ℝ) (x : SpatialPoint) :=
  L A f x - ∑ k, connection A g x k * grad f x k

variable {A g : TensorField} {f u : SpatialPoint → ℝ} {x : SpatialPoint}

theorem covL_eq :
    covL A g f x = ∑ i, ∑ j, A x i j * coordinateHessian g f x i j :=
  (L_covariant A g f x).symm

theorem covL_scale (A g : TensorField) (hf : ContDiffAt ℝ 2 f x) (s : ℝ) :
    covL A g (fun y => s * f y) x = s * covL A g f x := by
  rw [covL,covL,L_const_mul A hf,mul_sub,Finset.mul_sum]
  refine congrArg₂ (·-·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  unfold grad
  rw [grad_const_mul (hf.differentiableAt (by norm_num)),mul_left_comm]

theorem same_gradient (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax (fun y => f y - u y) x) : grad f x = grad u x := by
  have h := hm.fderiv_eq_zero
  rw [fderiv_fun_sub (hf.differentiableAt (by norm_num))
      (hu.differentiableAt (by norm_num)),sub_eq_zero] at h
  funext i
  exact congrArg (fun T : SpatialPoint →L[ℝ] ℝ => T (spatialDirection i)) h

theorem covL_max (g : TensorField) (ha : (A x).PosDef)
    (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (hm : IsLocalMax (fun y => f y - u y) x) :
    covL A g f x ≤ covL A g u x := by
  rw [covL,covL,same_gradient hf hu hm]
  gcongr
  exact L_max ha hf hu hm

theorem Parameters.signed_first (D : Parameters) (U : Fields) {s : ℝ}
    (hf : ContDiffAt ℝ 2 U.f x) (h : L (D.A U) U.f x = D.firstRhs U x) :
    covL (D.A U) U.g (fun y => s * U.f y) x = D.c U x * (s * U.f x) := by
  rw [covL_scale _ _ hf,covL,h,firstRhs]
  simp only [grad,add_sub_cancel_right]
  ring

theorem Parameters.c_pos (D : Parameters) (U : Fields) (hτ : 0 < D.τ) (x : SpatialPoint) :
    0 < D.c U x := mul_pos hτ (inv_pos.mpr (EndBarrier.flux_range _ _ _ _).1)

end JSPPenrose.FixedProfileJet.Exterior
