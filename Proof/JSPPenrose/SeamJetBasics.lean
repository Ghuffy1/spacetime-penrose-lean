import JSPPenrose.CollarLeafRestriction
import JSPPenrose.GaussianMomentumInterpolation
import JSPPenrose.GaussianInterpolationTail
import JSPPenrose.GaussianMixedInterpolation
import JSPPenrose.CoordinateConnection
import JSPPenrose.BoundaryCoordinateOperator
import JSPPenrose.CollarBlockConnection
import JSPPenrose.CoordinateConstraintLocality
import JSPPenrose.MomentumFlux
import JSPPenrose.SurfaceNormalField
import JSPPenrose.ScalarCoefficientExtension
import JSPPenrose.CollarScalarCurvature

/-! Normal trace and rescaled points for the full metric transition. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
noncomputable section

namespace JSPPenrose.CollarCoordinates
open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace

def gaussianNormalTrace (leaf normalDerivative : LeafMatrix) : ℝ :=
  ∑ first, ∑ second, leaf⁻¹ first second * normalDerivative first second

theorem gaussian_partialDerivative_mul {function : ℝ → ℝ} {scalar : SpatialPoint → ℝ}
    {point : SpatialPoint} (hfunction : DifferentiableAt ℝ function (point 0))
    (hscalar : DifferentiableAt ℝ scalar point) (direction : SpatialIndex) :
    partialDerivative direction (fun other => function (other 0) * scalar other) point =
      function (point 0) * partialDerivative direction scalar point +
        (deriv function (point 0) * (spatialDirection direction) 0) * scalar point := by
  have htime := (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).differentiableAt (x := point)
  have hchain := (hfunction.hasFDerivAt.comp point
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).hasFDerivAt).fderiv
  have hvalue : partialDerivative direction (fun other => function (other 0)) point =
      deriv function (point 0) * (spatialDirection direction) 0 := by
    change fderiv ℝ (function ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)) point
      (spatialDirection direction) = _
    rw [hchain, ContinuousLinearMap.comp_apply]
    exact fderiv_eq_deriv_mul
  have hf : DifferentiableAt ℝ (fun other : SpatialPoint => function (other 0)) point :=
    hfunction.comp point htime
  rw [partialDerivative_mul hf hscalar, hvalue]
  ring

def gaussianJetPoint (parameter : ℝ × ℝ × ℝ × SurfacePoint) : SpatialPoint :=
  leafInclusion (parameter.1 * parameter.2.1) parameter.2.2.2

theorem gaussianJetPoint_contDiff : ContDiff ℝ ∞ gaussianJetPoint := by
  have hinclude : ContDiff ℝ ∞ (fun parameter : ℝ × ℝ × ℝ × SurfacePoint =>
      BoundaryModel.inclusion parameter.2.2.2) :=
    BoundaryModel.inclusion.contDiff.comp contDiff_snd.snd.snd
  exact hinclude.add ((contDiff_fst.mul contDiff_snd.fst).smul contDiff_const)

theorem gaussianMomentumCutoff_deriv_zero_of_le {left right time : ℝ}
    (horder : left < right) (htime : time ≤ left) :
    deriv (CollarConstraint.gaussianMomentumCutoff left right) time = 0 := by
  have hvalue := CollarConstraint.gaussianMomentumCutoff_eq_one horder htime
  have hmaximum : IsLocalMax (CollarConstraint.gaussianMomentumCutoff left right) time := by
    apply Filter.Eventually.of_forall
    intro other
    simpa only [hvalue] using (CollarConstraint.gaussianMomentumCutoff_range left right other).2
  exact hmaximum.deriv_eq_zero

theorem gaussianMomentumCutoff_deriv_zero_of_ge {left right time : ℝ}
    (horder : left < right) (htime : right ≤ time) :
    deriv (CollarConstraint.gaussianMomentumCutoff left right) time = 0 := by
  have hvalue := CollarConstraint.gaussianMomentumCutoff_eq_zero horder htime
  have hminimum : IsLocalMin (CollarConstraint.gaussianMomentumCutoff left right) time := by
    apply Filter.Eventually.of_forall
    intro other
    simpa only [hvalue] using (CollarConstraint.gaussianMomentumCutoff_range left right other).1
  exact hminimum.deriv_eq_zero

end JSPPenrose.CollarCoordinates
