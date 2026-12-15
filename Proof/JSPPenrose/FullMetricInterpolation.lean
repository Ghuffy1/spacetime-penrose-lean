import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.FullMetricPrincipalPart
import JSPPenrose.FullMetricCrossTerm

/-!
The full metric interpolation and every actual coordinate first and second
partial derivative, including normal-tangential second derivatives.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullSmoothedMetric (reference difference : TensorField) (scale : ℝ) : TensorField :=
  fun point => reference point +
    CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
      scale (point 0) • difference point

theorem fullSmoothedMetric_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference) (scale : ℝ) :
    ContDiff ℝ ∞ (fullSmoothedMetric reference difference scale) := by
  have htime : ContDiff ℝ ∞ (fun point : SpatialPoint => point 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff
  exact hreference.add ((contDiff_const.mul
    (CollarConstraint.gaussianSmoothingCutoff_smooth.comp (contDiff_const.mul htime))).smul hdifference)

theorem fullSmoothedMetric_partial (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (scale : ℝ) (hscale : scale ≠ 0) (point : SpatialPoint) (direction : SpatialIndex) :
    tensorPartialDerivative direction (fullSmoothedMetric reference difference scale) point =
      tensorPartialDerivative direction reference point +
        CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
          scale (point 0) • tensorPartialDerivative direction difference point +
        (deriv CollarConstraint.gaussianSmoothingCutoff (scale * point 0) *
          (spatialDirection direction) 0) • difference point := by
  have hweight := CollarConstraint.gaussianInterpolationWeight_hasDerivAt
    CollarConstraint.gaussianSmoothingCutoff
    (CollarConstraint.gaussianSmoothingCutoff_smooth.differentiable (by simp)) scale (point 0) hscale
  ext row column
  have href := (tensorEntryMap row column).differentiableAt.comp point
    (hreference.differentiable (by simp) point)
  have hdiff : DifferentiableAt ℝ (fun y => difference y row column) point :=
    (tensorEntryMap row column).differentiableAt.comp point
    (hdifference.differentiable (by simp) point)
  have hweightSpace : DifferentiableAt ℝ
      (fun other : SpatialPoint => CollarConstraint.gaussianInterpolationWeight
        CollarConstraint.gaussianSmoothingCutoff scale (other 0)) point :=
    hweight.differentiableAt.comp (f := fun y : SpatialPoint => y 0) point
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).differentiableAt
  change partialDerivative direction (fun other => reference other row column +
    CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
      scale (other 0) * difference other row column) point = _
  have hadd := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (fderiv_fun_add href (hweightSpace.mul hdiff))
  change partialDerivative direction (fun other => reference other row column +
    CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
      scale (other 0) * difference other row column) point =
      partialDerivative direction (fun other => reference other row column) point +
        partialDerivative direction (fun other =>
          CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
            scale (other 0) * difference other row column) point at hadd
  rw [hadd, gaussian_partialDerivative_mul hweight.differentiableAt hdiff, hweight.deriv]
  simp only [tensorPartialDerivative, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem full_tensorPartial_smooth (field : TensorField)
    (hsmooth : ContDiff ℝ ∞ field) (direction : SpatialIndex) :
    ContDiff ℝ ∞ (tensorPartialDerivative direction field) := by
  apply contDiff_pi.mpr
  intro row
  apply contDiff_pi.mpr
  intro column
  have hentry := (tensorEntryMap row column).contDiff.comp hsmooth
  exact (hentry.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem full_tensorPartial_add (first second : TensorField)
    (hfirst : Differentiable ℝ first) (hsecond : Differentiable ℝ second)
    (point : SpatialPoint) (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => first other + second other) point =
      tensorPartialDerivative direction first point + tensorPartialDerivative direction second point := by
  ext row column
  have hfirstEntry := (tensorEntryMap row column).differentiableAt.comp point (hfirst point)
  have hsecondEntry := (tensorEntryMap row column).differentiableAt.comp point (hsecond point)
  exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (fderiv_fun_add hfirstEntry hsecondEntry)

theorem full_tensorPartial_time_smul (function : ℝ → ℝ) (field : TensorField)
    (hfunction : Differentiable ℝ function) (hfield : Differentiable ℝ field)
    (point : SpatialPoint) (direction : SpatialIndex) :
    tensorPartialDerivative direction (fun other => function (other 0) • field other) point =
      function (point 0) • tensorPartialDerivative direction field point +
        (deriv function (point 0) * (spatialDirection direction) 0) • field point := by
  ext row column
  exact gaussian_partialDerivative_mul (hfunction (point 0))
    ((tensorEntryMap row column).differentiableAt.comp point (hfield point)) direction

theorem fullSmoothedMetric_second (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (scale : ℝ) (hscale : scale ≠ 0) (point : SpatialPoint) (first second : SpatialIndex) :
    tensorPartialDerivative first (tensorPartialDerivative second (fullSmoothedMetric reference difference scale)) point =
      tensorPartialDerivative first (tensorPartialDerivative second reference) point +
        CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
          scale (point 0) • tensorPartialDerivative first (tensorPartialDerivative second difference) point +
        (deriv CollarConstraint.gaussianSmoothingCutoff (scale * point 0) *
          (spatialDirection first) 0) • tensorPartialDerivative second difference point +
        (deriv CollarConstraint.gaussianSmoothingCutoff (scale * point 0) *
          (spatialDirection second) 0) • tensorPartialDerivative first difference point +
        (scale * deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * point 0) *
          (spatialDirection first) 0 * (spatialDirection second) 0) • difference point := by
  let weight := CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff scale
  let firstWeight := fun time => deriv CollarConstraint.gaussianSmoothingCutoff (scale * time) *
    (spatialDirection second) 0
  have hweight : ContDiff ℝ ∞ weight := contDiff_const.mul
    (CollarConstraint.gaussianSmoothingCutoff_smooth.comp (contDiff_const.mul contDiff_id))
  have hcutoffFirst := (contDiff_infty_iff_deriv.mp CollarConstraint.gaussianSmoothingCutoff_smooth).2
  have hfirstWeight : ContDiff ℝ ∞ firstWeight :=
    (hcutoffFirst.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hfirstWeightDerivative : deriv firstWeight (point 0) =
      scale * deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * point 0) *
        (spatialDirection second) 0 := by
    have hchain := (hcutoffFirst.differentiable (by simp) (scale * point 0)).hasDerivAt.scomp (point 0)
      (hasDerivAt_const_mul scale)
    simpa only [firstWeight, Function.comp_apply, smul_eq_mul] using
      (hchain.mul_const ((spatialDirection second) 0)).deriv
  have hweightDerivative : deriv weight (point 0) =
      deriv CollarConstraint.gaussianSmoothingCutoff (scale * point 0) :=
    (CollarConstraint.gaussianInterpolationWeight_hasDerivAt
      CollarConstraint.gaussianSmoothingCutoff
      (CollarConstraint.gaussianSmoothingCutoff_smooth.differentiable (by simp)) scale (point 0) hscale).deriv
  have hfirstIdentity : tensorPartialDerivative second (fullSmoothedMetric reference difference scale) =
      (fun other => (tensorPartialDerivative second reference other + weight (other 0) •
        tensorPartialDerivative second difference other) + firstWeight (other 0) • difference other) := by
    funext other
    exact fullSmoothedMetric_partial reference difference hreference hdifference scale hscale other second
  rw [hfirstIdentity]
  have hweightSpace : ContDiff ℝ ∞ (fun other : SpatialPoint => weight (other 0)) :=
    hweight.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff
  have hfirstWeightSpace : ContDiff ℝ ∞ (fun other : SpatialPoint => firstWeight (other 0)) :=
    hfirstWeight.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff
  have hreferenceFirst := full_tensorPartial_smooth reference hreference second
  have hdifferenceFirst := full_tensorPartial_smooth difference hdifference second
  erw [full_tensorPartial_add _ _
    ((hreferenceFirst.add (hweightSpace.smul hdifferenceFirst)).differentiable (by simp))
    ((hfirstWeightSpace.smul hdifference).differentiable (by simp)),
    full_tensorPartial_add _ _ (hreferenceFirst.differentiable (by simp))
      ((hweightSpace.smul hdifferenceFirst).differentiable (by simp)),
    full_tensorPartial_time_smul weight _ (hweight.differentiable (by simp))
      (hdifferenceFirst.differentiable (by simp)),
    full_tensorPartial_time_smul firstWeight _ (hfirstWeight.differentiable (by simp))
      (hdifference.differentiable (by simp)), hweightDerivative, hfirstWeightDerivative]
  ext row column
  simp only [weight, firstWeight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def fullRegularSecondJet (reference difference : TensorField) (scale : ℝ)
    (point : SpatialPoint) (first second : SpatialIndex) : CovariantTensor :=
  tensorPartialDerivative first (tensorPartialDerivative second reference) point +
    CollarConstraint.gaussianInterpolationWeight CollarConstraint.gaussianSmoothingCutoff
      scale (point 0) • tensorPartialDerivative first (tensorPartialDerivative second difference) point +
    (deriv CollarConstraint.gaussianSmoothingCutoff (scale * point 0) *
      (spatialDirection first) 0) • tensorPartialDerivative second difference point +
    (deriv CollarConstraint.gaussianSmoothingCutoff (scale * point 0) *
      (spatialDirection second) 0) • tensorPartialDerivative first difference point

theorem fullSmoothedMetric_symmetric (reference difference : TensorField)
    (hreference : ∀ point, (reference point).IsSymm)
    (hdifference : ∀ point, (difference point).IsSymm) (scale : ℝ) (point : SpatialPoint) :
    (fullSmoothedMetric reference difference scale point).IsSymm := by
  change (reference point + _ • difference point).IsSymm
  exact (hreference point).add ((hdifference point).smul _)

theorem fullSmoothedMetric_scalarCurvature (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hsymmetric : ∀ point, (reference point).IsSymm)
    (hdifferenceSymmetric : ∀ point, (difference point).IsSymm)
    (scale : ℝ) (hscale : scale ≠ 0) (point : SpatialPoint)
    (hdet : (fullSmoothedMetric reference difference scale point).det ≠ 0) :
    coordinateScalarCurvature (fullSmoothedMetric reference difference scale) point =
      metricScalarCurvatureJet (fullSmoothedMetric reference difference scale point)
        (fun direction => tensorPartialDerivative direction
          (fullSmoothedMetric reference difference scale) point)
        (fullRegularSecondJet reference difference scale point) -
      (scale * deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * point 0)) *
        fullNormalTrace (fullSmoothedMetric reference difference scale point) (difference point) := by
  rw [coordinateScalarCurvature_eq_metricJet
    (fullSmoothedMetric_contDiff reference difference hreference hdifference scale).contDiffAt hdet]
  have hsecond : (fun first second => tensorPartialDerivative first
      (tensorPartialDerivative second (fullSmoothedMetric reference difference scale)) point) =
      (fun first second => fullRegularSecondJet reference difference scale point first second +
        normalSecondJet (difference point)
          (scale * deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * point 0)) first second) := by
    funext first second
    exact fullSmoothedMetric_second reference difference hreference hdifference scale hscale point first second
  rw [hsecond, metricScalarCurvatureJet_normal_second _
    (fullSmoothedMetric_symmetric reference difference hsymmetric hdifferenceSymmetric scale point)]

theorem fullSmoothedMetric_scalarCurvature_ge_regular (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hsymmetric : ∀ point, (reference point).IsSymm)
    (hdifferenceSymmetric : ∀ point, (difference point).IsSymm)
    (scale : ℝ) (hscale : 0 < scale) (point : SpatialPoint)
    (hdet : (fullSmoothedMetric reference difference scale point).det ≠ 0)
    (htrace : 0 ≤ fullNormalTrace (fullSmoothedMetric reference difference scale point) (difference point)) :
    metricScalarCurvatureJet (fullSmoothedMetric reference difference scale point)
        (fun direction => tensorPartialDerivative direction
          (fullSmoothedMetric reference difference scale) point)
        (fullRegularSecondJet reference difference scale point) ≤
      coordinateScalarCurvature (fullSmoothedMetric reference difference scale) point := by
  rw [fullSmoothedMetric_scalarCurvature reference difference hreference hdifference
    hsymmetric hdifferenceSymmetric scale hscale.ne' point hdet]
  have hconcavity := CollarConstraint.gaussianSmoothingCutoff_concavity (scale * point 0)
  have hterm : (scale * deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * point 0)) *
      fullNormalTrace (fullSmoothedMetric reference difference scale point) (difference point) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale.le hconcavity) htrace
  linarith only [hterm]

theorem fullSmoothedMomentum_divergence (metric reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (left right scale : ℝ) (point : SpatialPoint) (index : SpatialIndex) :
    tensorDivergence metric (gaussianSmoothedMomentum reference difference left right scale) point index =
      fullTensorDivergenceJet (metric point)
        (fun direction => tensorPartialDerivative direction metric point)
        (gaussianSmoothedMomentum reference difference left right scale point)
        (fun direction => tensorPartialDerivative direction reference point +
          CollarConstraint.gaussianMomentumCutoff left right (scale * point 0) •
            tensorPartialDerivative direction difference point) index +
      (scale * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * point 0)) *
        fullNormalRowContraction (metric point) (difference point) index := by
  rw [tensorDivergence_eq_fullJet]
  have hfirst : (fun direction => tensorPartialDerivative direction
      (gaussianSmoothedMomentum reference difference left right scale) point) =
      (fun direction => (tensorPartialDerivative direction reference point +
        CollarConstraint.gaussianMomentumCutoff left right (scale * point 0) •
          tensorPartialDerivative direction difference point) +
        ((scale * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * point 0)) *
          (spatialDirection direction) 0) • difference point) := by
    funext direction
    exact gaussianSmoothedMomentum_partial reference difference hreference hdifference left right scale point direction
  rw [hfirst, fullTensorDivergenceJet_normal_first]

end

end JSPPenrose.CollarCoordinates
