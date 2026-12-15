import JSPPenrose.BrayHalfJet

/-! Smooth lower tests suffice for the chart expansion inequalities. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

open scoped ContDiff Matrix.Norms.Elementwise
open FixedProfileJet.Exterior EllipticPdes.Sobolev CompactFlatHessian
open Matrix Elliptic CoupledWarp AsymptoticEnd
set_option backward.isDefEq.respectTransparency false
namespace Jet

variable {φ : SpatialPoint → ℝ} {x : SpatialPoint}

def q (x y : SpatialPoint) := ‖y-x‖^2
def lower (φ : SpatialPoint → ℝ) (x : SpatialPoint) (t : ℝ) (y : SpatialPoint) :=
  model φ x y - t * q x y

theorem q_smooth (x : SpatialPoint) : ContDiff ℝ ∞ (q x) :=
  (show ContDiff ℝ ∞ (fun y => y-x) from contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)

theorem lower_smooth (φ : SpatialPoint → ℝ) (x : SpatialPoint) (t : ℝ) :
    ContDiff ℝ ∞ (lower φ x t) :=
  (model_smooth _ _).sub (contDiff_const.mul (q_smooth _))

theorem lower_lt (h : ContDiffAt ℝ 2 φ x) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ y in 𝓝 x, y ≠ x → lower φ x t y < φ y := by
  filter_upwards [error_bound h (half_pos ht)] with y hy hn
  have hp := mul_pos (half_pos ht) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  unfold lower q
  linarith only [(abs_le.mp hy).1,hp]

@[simp] theorem lower_self (φ : SpatialPoint → ℝ) (x : SpatialPoint) (t : ℝ) :
    lower φ x t x = φ x := by simp [lower,q]

theorem partial_second (h : ContDiffAt ℝ 2 φ x) (i j : SpatialIndex) :
    partialD i (partialD j φ) x =
      fderiv ℝ (fderiv ℝ φ) x (spatialDirection i) (spatialDirection j) := by
  have hd := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  unfold partialD
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [spatialDirection]

theorem lower_deriv (φ : SpatialPoint → ℝ) (x : SpatialPoint) (t : ℝ)
    (j : SpatialIndex) (y : SpatialPoint) :
    partialD j (lower φ x t) y = partialD j (model φ x) y - t * partialD j (q x) y := by
  have hd := (q_smooth x).differentiable (by simp) y
  unfold lower
  rw [grad_subtract ((model_smooth _ _).differentiable (by simp) _) (hd.const_mul t),
    grad_const_mul hd t]

theorem lower_grad (h : ContDiffAt ℝ 2 φ x) (t : ℝ) :
    grad (lower φ x t) x = grad φ x := by
  have hm : IsLocalMin (q x) x := Eventually.of_forall fun _ => by simp [q]
  funext i
  unfold grad
  rw [lower_deriv]
  unfold partialD
  rw [first_model h,hm.fderiv_eq_zero]
  simp

theorem lower_hess (h : ContDiffAt ℝ 2 φ x) (g : TensorField) (t : ℝ) :
    coordinateHessian g (lower φ x t) x =
      coordinateHessian g φ x - t • hess (q x) x := by
  have hg (i : SpatialIndex) : partialD i (lower φ x t) x = partialD i φ x :=
    congrFun (lower_grad h t) i
  have hm : ContDiffAt ℝ 2 (model φ x) x := (model_smooth _ _).contDiffAt.of_le (by simp)
  have hq : ContDiffAt ℝ 2 (q x) x := (q_smooth _).contDiffAt.of_le (by simp)
  have hh (i j : SpatialIndex) : partialD i (partialD j (lower φ x t)) x =
      partialD i (partialD j φ) x - t * partialD i (partialD j (q x)) x := by
    rw [show partialD j (lower φ x t) = _ from funext (lower_deriv φ x t j),
      grad_subtract (partial_diff hm j) ((partial_diff hq j).const_mul t),
      grad_const_mul (partial_diff hq j) t,partial_second hm,second_model h,partial_second h]
  ext i j
  change partialD i (partialD j (lower φ x t)) x -
      ∑ k, coordinateChristoffel g x k i j * partialD k (lower φ x t) x =
    (partialD i (partialD j φ) x - ∑ k, coordinateChristoffel g x k i j * partialD k φ x) -
      t * partialD i (partialD j (q x)) x
  simp only [hh,hg]
  ring

theorem lower_limit (h : ContDiffAt ℝ 2 φ x) {g : TensorField} (hg : (g x).PosDef)
    (K : TensorField) (s : ℝ) (hv : grad φ x ≠ 0) :
    Tendsto (fun t : ℝ => levelTest g K s (lower φ x t) x) (𝓝[>] 0)
      (𝓝 (levelTest g K s φ x)) := by
  have hh : Tendsto (fun t : ℝ => coordinateHessian g (lower φ x t) x)
      (𝓝[>] 0) (𝓝 (coordinateHessian g φ x)) := by
    simp_rw [lower_hess h]
    simpa only [zero_smul,sub_zero] using
      (show Continuous (fun t : ℝ => coordinateHessian g φ x - t • hess (q x) x)
        from by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  unfold levelTest
  simp_rw [lower_grad h]
  exact tangential_limit tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    hh tendsto_const_nhds tendsto_const_nhds (covSquare_pos hg.inv hv)

end Jet

end JSPPenrose.BrayHalf

