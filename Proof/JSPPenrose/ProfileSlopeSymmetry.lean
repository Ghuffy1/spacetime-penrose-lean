import JSPPenrose.ProfileSlopeFamily

/-! Symmetry of the slope operator, including the radial elliptic extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open JSPPenrose.CoupledWarp

theorem tail_symmetric (P : ℝ) (v : SpatialPoint) :
    (radialSlopeTailDerivative P v).IsSymmetric := by
  intro x y
  change inner ℝ (radialSlopeTailDerivative P v x) y =
    inner ℝ x (radialSlopeTailDerivative P v y)
  simp only [radialSlopeTailDerivative, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    smul_eq_mul]
  rw [real_inner_comm x v]
  ring

theorem profile_slope_symmetric (scale : ℝ) (h : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density z : SpatialPoint → ℝ)
    (P : ℝ) (x v : SpatialPoint) :
    (fderiv ℝ (metricProfileEllipticExtension scale h frame density z P x) v).IsSymmetric := by
  rw [(hasFDerivAt_metricProfileEllipticExtension scale h frame density z P x v).fderiv]
  exact (metricProfileSlopeDerivative_symmetric scale h frame density z 0 x v).add (tail_symmetric P v)

end JSPPenrose.CompactFlatHessian
