import JSPPenrose.FullMetricInterpolation

/-!
The full regular metric jets in inverse scale and rescaled time. These
finite families contain every mixed second derivative of the metric.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullRescaledMetric (reference difference : TensorField)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) : CovariantTensor :=
  reference (gaussianJetPoint parameter) +
    (parameter.1 * CollarConstraint.gaussianSmoothingCutoff parameter.2.1) • difference (gaussianJetPoint parameter)

def fullRescaledMetricFirst (reference difference : TensorField)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) (direction : SpatialIndex) : CovariantTensor :=
  tensorPartialDerivative direction reference (gaussianJetPoint parameter) +
    (parameter.1 * CollarConstraint.gaussianSmoothingCutoff parameter.2.1) •
      tensorPartialDerivative direction difference (gaussianJetPoint parameter) +
    (parameter.2.2.1 * (spatialDirection direction) 0) • difference (gaussianJetPoint parameter)

def fullRescaledMetricSecond (reference difference : TensorField)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) (first second : SpatialIndex) : CovariantTensor :=
  tensorPartialDerivative first (tensorPartialDerivative second reference) (gaussianJetPoint parameter) +
    (parameter.1 * CollarConstraint.gaussianSmoothingCutoff parameter.2.1) •
      tensorPartialDerivative first (tensorPartialDerivative second difference) (gaussianJetPoint parameter) +
    (parameter.2.2.1 * (spatialDirection first) 0) •
      tensorPartialDerivative second difference (gaussianJetPoint parameter) +
    (parameter.2.2.1 * (spatialDirection second) 0) •
      tensorPartialDerivative first difference (gaussianJetPoint parameter)

theorem fullRescaledMetric_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference) :
    ContDiff ℝ ∞ (fullRescaledMetric reference difference) := by
  exact (hreference.comp gaussianJetPoint_contDiff).add
    ((contDiff_fst.mul (CollarConstraint.gaussianSmoothingCutoff_smooth.comp contDiff_snd.fst)).smul
      (hdifference.comp gaussianJetPoint_contDiff))

theorem fullRescaledMetricFirst_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (direction : SpatialIndex) :
    ContDiff ℝ ∞ (fun parameter => fullRescaledMetricFirst reference difference parameter direction) := by
  exact (((full_tensorPartial_smooth reference hreference direction).comp gaussianJetPoint_contDiff).add
    ((contDiff_fst.mul (CollarConstraint.gaussianSmoothingCutoff_smooth.comp contDiff_snd.fst)).smul
      ((full_tensorPartial_smooth difference hdifference direction).comp gaussianJetPoint_contDiff))).add
    ((contDiff_snd.snd.fst.mul contDiff_const).smul (hdifference.comp gaussianJetPoint_contDiff))

theorem fullRescaledMetricSecond_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (first second : SpatialIndex) :
    ContDiff ℝ ∞ (fun parameter => fullRescaledMetricSecond reference difference parameter first second) := by
  have hreferenceSecond := full_tensorPartial_smooth (tensorPartialDerivative second reference)
    (full_tensorPartial_smooth reference hreference second) first
  have hdifferenceSecond := full_tensorPartial_smooth (tensorPartialDerivative second difference)
    (full_tensorPartial_smooth difference hdifference second) first
  exact (((hreferenceSecond.comp gaussianJetPoint_contDiff).add
    ((contDiff_fst.mul (CollarConstraint.gaussianSmoothingCutoff_smooth.comp contDiff_snd.fst)).smul
      (hdifferenceSecond.comp gaussianJetPoint_contDiff))).add
    ((contDiff_snd.snd.fst.mul contDiff_const).smul
      ((full_tensorPartial_smooth difference hdifference second).comp gaussianJetPoint_contDiff))).add
    ((contDiff_snd.snd.fst.mul contDiff_const).smul
      ((full_tensorPartial_smooth difference hdifference first).comp gaussianJetPoint_contDiff))

theorem fullRescaledMetricJets_actual (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (scale : ℝ) (hscale : scale ≠ 0) (time : ℝ) (point : SurfacePoint) :
    let parameter := (scale⁻¹, scale * time,
      deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point)
    fullRescaledMetric reference difference parameter =
      fullSmoothedMetric reference difference scale (leafInclusion time point) ∧
    (∀ direction, fullRescaledMetricFirst reference difference parameter direction =
      tensorPartialDerivative direction (fullSmoothedMetric reference difference scale) (leafInclusion time point)) ∧
    ∀ first second, fullRescaledMetricSecond reference difference parameter first second =
      fullRegularSecondJet reference difference scale (leafInclusion time point) first second := by
  have htime : scale⁻¹ * (scale * time) = time := by
    rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
  have hpoint : gaussianJetPoint (scale⁻¹, scale * time,
      deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point) = leafInclusion time point := by
    exact congrArg (fun time => leafInclusion time point) htime
  constructor
  · simp only [fullRescaledMetric, hpoint, fullSmoothedMetric,
      CollarConstraint.gaussianInterpolationWeight, leafInclusion_zero]
  · constructor
    · intro direction
      rw [fullSmoothedMetric_partial reference difference hreference hdifference scale hscale]
      simp only [fullRescaledMetricFirst, hpoint, CollarConstraint.gaussianInterpolationWeight,
        leafInclusion_zero]
    · intro first second
      simp only [fullRescaledMetricSecond, fullRegularSecondJet, hpoint,
        CollarConstraint.gaussianInterpolationWeight, leafInclusion_zero]

theorem fullRescaledMetricJets_zero (reference difference : TensorField)
    (rescaledTime cutoffDerivative : ℝ) (point : SurfacePoint) :
    fullRescaledMetric reference difference (0, rescaledTime, cutoffDerivative, point) =
      reference (leafInclusion 0 point) ∧
    (∀ direction, fullRescaledMetricFirst reference difference (0, rescaledTime, cutoffDerivative, point)
        direction = tensorPartialDerivative direction reference (leafInclusion 0 point) +
          (cutoffDerivative * (spatialDirection direction) 0) • difference (leafInclusion 0 point)) ∧
    ∀ first second, fullRescaledMetricSecond reference difference (0, rescaledTime, cutoffDerivative, point)
        first second = tensorPartialDerivative first (tensorPartialDerivative second reference) (leafInclusion 0 point) +
          (cutoffDerivative * (spatialDirection first) 0) • tensorPartialDerivative second difference (leafInclusion 0 point) +
          (cutoffDerivative * (spatialDirection second) 0) • tensorPartialDerivative first difference (leafInclusion 0 point) := by
  simp only [fullRescaledMetric, fullRescaledMetricFirst, fullRescaledMetricSecond,
    gaussianJetPoint, zero_mul, zero_smul, add_zero, forall_const, true_and]

theorem full_difference_seam_jets (reference difference joined : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (_hjoined : ContDiff ℝ ∞ joined)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (point : SurfacePoint) :
    (∀ direction, tensorPartialDerivative direction joined (leafInclusion 0 point) =
      tensorPartialDerivative direction reference (leafInclusion 0 point) +
        (spatialDirection direction) 0 • difference (leafInclusion 0 point)) ∧
    ∀ first second, tensorPartialDerivative first (tensorPartialDerivative second joined) (leafInclusion 0 point) =
      tensorPartialDerivative first (tensorPartialDerivative second reference) (leafInclusion 0 point) +
        (spatialDirection first) 0 • tensorPartialDerivative second difference (leafInclusion 0 point) +
        (spatialDirection second) 0 • tensorPartialDerivative first difference (leafInclusion 0 point) := by
  have hfunction : joined = fun point => reference point + (point 0) • difference point := funext hequality
  have htimeSmooth : ContDiff ℝ ∞ (fun point : SpatialPoint => point 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).contDiff
  have hfirst (direction : SpatialIndex) : tensorPartialDerivative direction joined =
      (fun other => (tensorPartialDerivative direction reference other + (other 0) • tensorPartialDerivative direction difference other) +
        (spatialDirection direction) 0 • difference other) := by
    funext other
    erw [hfunction, full_tensorPartial_add _ _ (hreference.differentiable (by simp))
      ((htimeSmooth.smul hdifference).differentiable (by simp)),
      full_tensorPartial_time_smul (fun time : ℝ => time) difference differentiable_id
        (hdifference.differentiable (by simp))]
    simp only [deriv_id'', one_mul, add_assoc]
  constructor
  · intro direction
    rw [hfirst]
    simp only [leafInclusion_zero, zero_smul, add_zero]
  · intro first second
    rw [hfirst second]
    have hreferencePartial := full_tensorPartial_smooth reference hreference second
    have hdifferencePartial := full_tensorPartial_smooth difference hdifference second
    have htimeProduct := htimeSmooth.smul hdifferencePartial
    erw [full_tensorPartial_add _ _
      ((hreferencePartial.add htimeProduct).differentiable (by simp))
      ((hdifference.const_smul ((spatialDirection second) 0)).differentiable (by simp)),
      full_tensorPartial_add _ _ (hreferencePartial.differentiable (by simp))
        (htimeProduct.differentiable (by simp)),
      full_tensorPartial_time_smul (fun time : ℝ => time) (tensorPartialDerivative second difference)
        differentiable_id (hdifferencePartial.differentiable (by simp))]
    have hconstant := full_tensorPartial_time_smul
      (fun _ : ℝ => (spatialDirection second) 0) difference (differentiable_const _)
      (hdifference.differentiable (by simp)) (leafInclusion 0 point) first
    rw [hconstant]
    simp only [leafInclusion_zero, deriv_id'', deriv_const, one_mul, zero_mul, zero_smul, add_zero, zero_add]

theorem fullRescaledMetricJets_reference_endpoint (reference difference : TensorField)
    (rescaledTime : ℝ) (point : SurfacePoint) :
    fullRescaledMetric reference difference (0, rescaledTime, 0, point) = reference (leafInclusion 0 point) ∧
    (∀ direction, fullRescaledMetricFirst reference difference (0, rescaledTime, 0, point) direction =
      tensorPartialDerivative direction reference (leafInclusion 0 point)) ∧
    ∀ first second, fullRescaledMetricSecond reference difference (0, rescaledTime, 0, point) first second =
      tensorPartialDerivative first (tensorPartialDerivative second reference) (leafInclusion 0 point) := by
  simp only [fullRescaledMetric, fullRescaledMetricFirst, fullRescaledMetricSecond,
    gaussianJetPoint, zero_mul, zero_smul, add_zero, forall_const, true_and]

theorem fullRescaledMetricJets_joined_endpoint (reference difference joined : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hjoined : ContDiff ℝ ∞ joined)
    (hequality : ∀ point : SpatialPoint, joined point = reference point + (point 0) • difference point)
    (rescaledTime : ℝ) (point : SurfacePoint) :
    fullRescaledMetric reference difference (0, rescaledTime, 1, point) = joined (leafInclusion 0 point) ∧
    (∀ direction, fullRescaledMetricFirst reference difference (0, rescaledTime, 1, point) direction =
      tensorPartialDerivative direction joined (leafInclusion 0 point)) ∧
    ∀ first second, fullRescaledMetricSecond reference difference (0, rescaledTime, 1, point) first second =
      tensorPartialDerivative first (tensorPartialDerivative second joined) (leafInclusion 0 point) := by
  have hzero := fullRescaledMetricJets_zero reference difference rescaledTime 1 point
  have hjoinedZero := full_difference_seam_jets reference difference joined
    hreference hdifference hjoined hequality point
  refine ⟨?_, ?_, ?_⟩
  · have h := hequality (leafInclusion 0 point)
    have hvalue : joined (leafInclusion 0 point) = reference (leafInclusion 0 point) := by
      simpa only [leafInclusion_zero, zero_smul, add_zero] using h
    exact hzero.1.trans hvalue.symm
  · intro direction
    have hvalue := hzero.2.1 direction
    simp only [one_mul] at hvalue
    exact hvalue.trans (hjoinedZero.1 direction).symm
  · intro first second
    have hvalue := hzero.2.2 first second
    simp only [one_mul] at hvalue
    exact hvalue.trans (hjoinedZero.2 first second).symm

end

end JSPPenrose.CollarCoordinates
