import JSPPenrose.SeamJetBasics

/-! Momentum interpolation and its exact values on either side of the transition. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
noncomputable section

namespace JSPPenrose.CollarCoordinates
open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace

def gaussianSmoothedMomentum (reference difference : TensorField)
    (left right scale : ℝ) : TensorField :=
  fun point => reference point +
    CollarConstraint.gaussianMomentumCutoff left right (scale * point 0) • difference point

theorem gaussianSmoothedMomentum_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (left right scale : ℝ) : ContDiff ℝ ∞ (gaussianSmoothedMomentum reference difference left right scale) :=
  hreference.add (((CollarConstraint.gaussianMomentumCutoff_smooth left right).comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff)).smul hdifference)

theorem gaussianSmoothedMomentum_partial (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (left right scale : ℝ) (point : SpatialPoint) (direction : SpatialIndex) :
    tensorPartialDerivative direction (gaussianSmoothedMomentum reference difference left right scale) point =
      tensorPartialDerivative direction reference point +
        CollarConstraint.gaussianMomentumCutoff left right (scale * point 0) •
          tensorPartialDerivative direction difference point +
        (scale * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * point 0) *
          (spatialDirection direction) 0) • difference point := by
  have hcutoff : ContDiff ℝ ∞ (fun time =>
      CollarConstraint.gaussianMomentumCutoff left right (scale * time)) :=
    (CollarConstraint.gaussianMomentumCutoff_smooth left right).comp (contDiff_const.mul contDiff_id)
  have hcutoffDerivative : deriv (fun time =>
      CollarConstraint.gaussianMomentumCutoff left right (scale * time)) (point 0) =
        scale * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * point 0) := by
    simpa only [Function.comp_apply, smul_eq_mul] using!
      (((CollarConstraint.gaussianMomentumCutoff_smooth left right).differentiable (by simp)
        (scale * point 0)).hasDerivAt.scomp (point 0) (hasDerivAt_const_mul scale)).deriv
  have hcutoffSpace : DifferentiableAt ℝ (fun other : SpatialPoint =>
      CollarConstraint.gaussianMomentumCutoff left right (scale * other 0)) point :=
    (hcutoff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff).differentiable (by simp) point
  ext row column
  have hreferenceEntry := (tensorEntryMap row column).differentiableAt.comp point
    (hreference.differentiable (by simp) point)
  have hdifferenceEntry : DifferentiableAt ℝ (fun y => difference y row column) point := (tensorEntryMap row column).differentiableAt.comp point
    (hdifference.differentiable (by simp) point)
  have hadd := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (fderiv_fun_add hreferenceEntry (hcutoffSpace.mul hdifferenceEntry))
  change partialDerivative direction (fun other => reference other row column +
      CollarConstraint.gaussianMomentumCutoff left right (scale * other 0) * difference other row column) point =
    partialDerivative direction (fun other => reference other row column) point +
      partialDerivative direction (fun other =>
        CollarConstraint.gaussianMomentumCutoff left right (scale * other 0) * difference other row column) point at hadd
  change partialDerivative direction (fun other => reference other row column +
      CollarConstraint.gaussianMomentumCutoff left right (scale * other 0) * difference other row column) point = _
  rw [hadd, gaussian_partialDerivative_mul (hcutoff.differentiable (by simp) (point 0)) hdifferenceEntry,
    hcutoffDerivative]
  simp only [tensorPartialDerivative, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def gaussianRescaledMomentum (reference difference : TensorField) (left right : ℝ)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) : CovariantTensor :=
  reference (gaussianJetPoint parameter) +
    CollarConstraint.gaussianMomentumCutoff left right parameter.2.1 • difference (gaussianJetPoint parameter)

theorem gaussianRescaledMomentum_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (left right : ℝ) : ContDiff ℝ ∞ (gaussianRescaledMomentum reference difference left right) :=
  (hreference.comp gaussianJetPoint_contDiff).add
    (((CollarConstraint.gaussianMomentumCutoff_smooth left right).comp contDiff_snd.fst).smul
      (hdifference.comp gaussianJetPoint_contDiff))

theorem gaussianSmoothedMomentum_eq_joined (tensor difference : TensorField)
    (left right scale : ℝ) (horder : left < right) (point : SpatialPoint)
    (hearly : scale * point 0 ≤ left) :
    gaussianSmoothedMomentum tensor difference left right scale point = tensor point + difference point := by
  rw [gaussianSmoothedMomentum, CollarConstraint.gaussianMomentumCutoff_eq_one horder hearly, one_smul]

theorem gaussianSmoothedMomentum_reference_germ (reference difference : TensorField)
    (left right scale : ℝ) (horder : left < right) (point : SpatialPoint)
    (htime : right < scale * point 0) :
    gaussianSmoothedMomentum reference difference left right scale =ᶠ[𝓝 point] reference := by
  have hnear : ∀ᶠ other : SpatialPoint in 𝓝 point, right < scale * other 0 :=
    continuousAt_const.eventually_lt
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous).continuousAt htime
  filter_upwards [hnear] with other hother
  simp only [gaussianSmoothedMomentum, CollarConstraint.gaussianMomentumCutoff_eq_zero horder hother.le,
    zero_smul, add_zero]

theorem gaussianSmoothedMomentum_symmetric (reference difference : TensorField)
    (hreference : ∀ point first second, reference point first second = reference point second first)
    (hdifference : ∀ point first second, difference point first second = difference point second first)
    (left right scale : ℝ) (point : SpatialPoint) (first second : SpatialIndex) :
    gaussianSmoothedMomentum reference difference left right scale point first second =
      gaussianSmoothedMomentum reference difference left right scale point second first := by
  simp only [gaussianSmoothedMomentum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hreference point first second, hdifference point first second]

end JSPPenrose.CollarCoordinates
