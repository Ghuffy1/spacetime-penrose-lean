import JSPPenrose.ConformalScale
import JSPPenrose.ConformalCovariantAlgebra

/-! The ordinary and covariant derivatives of the conformal connection change for a twice differentiable height. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g : TensorField} {u : SpatialPoint → ℝ} {x : SpatialPoint}

def covariantCorrection (g : TensorField) (u : SpatialPoint → ℝ) (x : SpatialPoint)
    (k a i j : SpatialIndex) : ℝ :=
  partialDerivative k (fun y => correction g u y a i j) x +
    connectionAction (coordinateChristoffel g x) (correction g u x) k a i j

theorem correction_differentiable (hg : (g x).PosDef) (hd : ContDiffAt ℝ 1 g x)
    (hu : ContDiffAt ℝ 2 u x) (a i j : SpatialIndex) :
    DifferentiableAt ℝ (fun y => correction g u y a i j) x := by
  have hv := contDiffAt_coordinateGradient_order 1 hd hu hg.det_pos.ne'
  have h := (contDiffAt_pi.mp hv a).differentiableAt (by norm_num)
  exact ((((diff_differentiable hu j).const_mul (delta a i)).add
    ((diff_differentiable hu i).const_mul (delta a j))).sub
      ((component_differentiable hd i j).mul h)).const_mul 2

theorem correction_partial (hg : (g x).PosDef) (hd : ContDiffAt ℝ 1 g x)
    (hu : ContDiffAt ℝ 2 u x) (k a i j : SpatialIndex) :
    partialDerivative k (fun y => correction g u y a i j) x =
    2 * (delta a i * partialDerivative k (partialDerivative j u) x +
      delta a j * partialDerivative k (partialDerivative i u) x -
      (partialDerivative k (fun y => g y i j) x * coordinateGradient g u x a +
        g x i j * partialDerivative k (fun y => coordinateGradient g u y a) x)) := by
  have hv := contDiffAt_coordinateGradient_order 1 hd hu hg.det_pos.ne'
  have h := (contDiffAt_pi.mp hv a).differentiableAt (by norm_num)
  have der := ((((diff_differentiable hu j).hasFDerivAt.const_mul (delta a i)).add
    ((diff_differentiable hu i).hasFDerivAt.const_mul (delta a j))).sub
      ((component_differentiable hd i j).hasFDerivAt.mul h.hasFDerivAt)).const_mul 2
  unfold correction changeTensor partialDerivative
  have he := der.fderiv
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply] at he
  rw [he]
  simp only [smul_apply,add_apply,
    sub_apply,smul_eq_mul,differential,partialDerivative]
  ring

theorem covariant_correction (hg : (g x).PosDef) (hd : ContDiffAt ℝ 1 g x)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i))
    (hu : ContDiffAt ℝ 2 u x) (k a i j : SpatialIndex) :
    covariantCorrection g u x k a i j =
    changeTensor (g x) (coordinateHessian g u x k) ((g x)⁻¹ *ᵥ coordinateHessian g u x k) a i j := by
  have h : vectorDerivative g (coordinateGradient g u) x k =
      (g x)⁻¹ *ᵥ coordinateHessian g u x k :=
    funext fun l => gradient_derivative g u hd hg hs hu k l
  unfold covariantCorrection
  rw [correction_partial hg hd hu,metric_compatibility g hg hs k i j,← h]
  exact derivative_algebra (coordinateChristoffel g x) (g x) hg.isHermitian.isSymm
    (differential u x) (coordinateGradient g u x) (fun l => partialDerivative k (partialDerivative l u) x)
    (fun l => partialDerivative k (fun y => coordinateGradient g u y l) x) k a i j

end JSPPenrose.CoordinateConformal
