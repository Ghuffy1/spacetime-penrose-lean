import JSPPenrose.TraceStrictTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A smooth lower test polynomial at a twice continuously differentiable
contact point. Its first jet agrees exactly and its second jet converges. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

open scoped ContDiff Matrix.Norms.Elementwise
open FixedProfileJet.Exterior EllipticPdes.Sobolev CompactFlatHessian
open Asymptotics
namespace Jet

variable {φ : SpatialPoint → ℝ} {x : SpatialPoint}

def first (φ : SpatialPoint → ℝ) (x : SpatialPoint) := fderiv ℝ φ x
def second (φ : SpatialPoint → ℝ) (x : SpatialPoint) := fderiv ℝ (fderiv ℝ φ) x

def model (φ : SpatialPoint → ℝ) (x y : SpatialPoint) : ℝ :=
  φ x + (first φ x (y-x) + (1/2 : ℝ) * second φ x (y-x) (y-x))

theorem model_smooth (φ : SpatialPoint → ℝ) (x : SpatialPoint) :
    ContDiff ℝ ∞ (model φ x) := by
  have hh : ContDiff ℝ ∞ (fun y => y-x) := contDiff_id.sub contDiff_const
  exact contDiff_const.add (((first φ x).contDiff.comp hh).add
    (contDiff_const.mul (((second φ x).contDiff.comp hh).clm_apply hh)))

@[simp] theorem model_self (φ : SpatialPoint → ℝ) (x : SpatialPoint) :
    model φ x x = φ x := by simp [model]

theorem model_deriv (h : ContDiffAt ℝ 2 φ x) (y : SpatialPoint) :
    fderiv ℝ (model φ x) y = first φ x + second φ x (y-x) := by
  have hlin : HasFDerivAt (fun z => z-x) (ContinuousLinearMap.id ℝ SpatialPoint) y :=
    (hasFDerivAt_id y).sub_const x
  have hA : HasFDerivAt (fun z => first φ x (z-x)) (first φ x) y :=
    (first φ x).hasFDerivAt.comp y hlin
  have hB : HasFDerivAt (fun z => second φ x (z-x)) (second φ x) y :=
    (second φ x).hasFDerivAt.comp y hlin
  have he := ((hA.add ((hB.clm_apply hlin).const_mul (1/2:ℝ))).const_add (φ x)).fderiv
  refine he.trans ?_
  have hs : second φ x (y-x) = (second φ x).flip (y-x) :=
    ContinuousLinearMap.ext (fun z => h.isSymmSndFDerivAt (by simp) (y-x) z)
  ext z
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,← hs]
  ring

theorem first_model (h : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (model φ x) x = fderiv ℝ φ x := by
  rw [model_deriv h,sub_self,map_zero,add_zero]
  rfl

theorem second_model (h : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ (model φ x)) x = fderiv ℝ (fderiv ℝ φ) x := by
  have hB : HasFDerivAt (fun z => second φ x (z-x)) (second φ x) x :=
    (second φ x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  rw [show fderiv ℝ (model φ x) = _ from funext (model_deriv h)]
  exact (hB.const_add (first φ x)).fderiv

theorem error_bound (h : ContDiffAt ℝ 2 φ x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |φ y - model φ x y| ≤ ε * ‖y-x‖^2 := by
  have hd := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hr : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ φ z - fderiv ℝ φ x -
      fderiv ℝ (fderiv ℝ φ) x (z-x)‖ ≤ ε * ‖z-x‖ :=
    isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt) he
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hr.and (nearby_diff h))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let B := closedBall x ‖y-x‖
  have hs : B ⊆ ball x r :=
    closedBall_subset_ball (by simpa only [mem_ball,dist_eq_norm] using hy)
  have hB (z : SpatialPoint) (hz : z ∈ B) :
      DifferentiableAt ℝ (fun w => φ w - model φ x w) z :=
    (hsub (hs hz)).2.sub ((model_smooth _ _).differentiable (by simp) _)
  have hbound (z : SpatialPoint) (hz : z ∈ B) :
      ‖fderiv ℝ (fun w => φ w - model φ x w) z‖ ≤ ε * ‖y-x‖ := by
    rw [fderiv_fun_sub (hsub (hs hz)).2 ((model_smooth _ _).differentiable (by simp) _),
      model_deriv h,← sub_sub]
    exact (hsub (hs hz)).1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [B,mem_closedBall,dist_eq_norm] using hz) he.le)
  have hb := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    hB hbound (mem_closedBall_self (norm_nonneg _)) (show y ∈ B by simp [B,dist_eq_norm])
  simpa only [model_self,sub_self,sub_zero,Real.norm_eq_abs,mul_assoc,sq] using hb

end Jet

end JSPPenrose.BrayHalf

