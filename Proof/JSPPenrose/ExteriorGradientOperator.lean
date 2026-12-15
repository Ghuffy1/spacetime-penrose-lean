import JSPPenrose.ExteriorEquations
import JSPPenrose.UniformNondivergenceEnergy

/-! The operator norm of the scalar derivative is bounded by twice the largest absolute partial derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem norm_fderiv_le_grad (f : SpatialPoint → ℝ) (x : SpatialPoint) :
    ‖fderiv ℝ f x‖ ≤ 2*‖grad f x‖ := by
  rw [norm_fderiv_eq_norm_gradient]
  have h (i : SpatialIndex) : ‖_root_.gradient f x i‖^2 ≤ ‖grad f x‖^2 := by
    rw [gradient_coordinate_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (grad f x) i) _
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← EuclideanSpace.norm_sq_eq] at hs
  norm_num [SpatialIndex] at hs
  nlinarith only [hs,norm_nonneg (grad f x),norm_nonneg (_root_.gradient f x)]

end JSPPenrose.FixedProfileJet.Exterior
