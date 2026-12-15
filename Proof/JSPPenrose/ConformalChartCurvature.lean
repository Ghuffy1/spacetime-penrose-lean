import JSPPenrose.ConformalRicciSplit
import JSPPenrose.ConformalLinear
import JSPPenrose.ConformalQuadratic

/-! The conformal Ricci and scalar curvature formulas in three dimensions at C² regularity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g : TensorField} {u : SpatialPoint → ℝ} {x : SpatialPoint}

theorem ricci (reg : ∀ᶠ y in 𝓝 x, Regular g u y)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i)) (i j : SpatialIndex) :
    coordinateRicci (rescale g u) x i j =
      coordinateRicci g x i j +
        (-2 * coordinateHessian g u x i j - 2 * g x i j * coordinateLaplacian g u x) +
          4 * (partialDerivative i u x * partialDerivative j u x - g x i j * gradientPairing g u u x) := by
  obtain ⟨hg,hd,hu⟩ := reg.self_of_nhds
  have hh : (coordinateHessian g u x).IsSymm :=
    Matrix.IsSymm.ext (fun i j => hessian_symmetric g u hs hu j i)
  rw [ricci_split reg hs]
  simp_rw [covariant_correction hg (hd.of_le (by norm_num)) hs hu]
  rw [linear hg hh]
  have hq : quadraticPart (correction g u x) i j =
      4 * (partialDerivative i u x * partialDerivative j u x - g x i j * gradientPairing g u u x) :=
    quadratic hg.isHermitian.isSymm (lower_inverse hg (differential u x)) i j
  rw [hq]
  rfl

theorem curvature (reg : ∀ᶠ y in 𝓝 x, Regular g u y)
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i)) :
    Real.exp (4*u x) * coordinateScalarCurvature (rescale g u) x =
      coordinateScalarCurvature g x - 8 * coordinateLaplacian g u x - 8 * gradientPairing g u u x := by
  have hg := reg.self_of_nhds.1
  have he : scale u x * coordinateScalarCurvature (rescale g u) x =
      ∑ i, ∑ j, (g x)⁻¹ i j * coordinateRicci (rescale g u) x i j := by
    unfold coordinateScalarCurvature
    rw [rescale_inverse u hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.smul_apply,smul_eq_mul,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (scale_pos u x).ne',
      one_mul]
  change scale u x * _ = _
  rw [he]
  simp_rw [ricci reg hs]
  exact scalar (g x) (coordinateHessian g u x) (differential u x) (coordinateRicci g x) hg

end JSPPenrose.CoordinateConformal
