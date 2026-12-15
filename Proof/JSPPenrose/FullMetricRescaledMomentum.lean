import JSPPenrose.SeamJetEnergy
import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.FullMetricRescaledJets

/-!
The actual momentum divergence of the full interpolated metric as a
finite rescaled family. The inverse-row correction is included explicitly.
-/

set_option backward.isDefEq.respectTransparency true

namespace JSPPenrose.CollarCoordinates

noncomputable section
set_option maxHeartbeats 440000

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullRescaledMomentumFirst (reference difference : TensorField) (left right : ℝ)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) (direction : SpatialIndex) : CovariantTensor :=
  tensorPartialDerivative direction reference (gaussianJetPoint parameter) +
    CollarConstraint.gaussianMomentumCutoff left right parameter.2.1 •
      tensorPartialDerivative direction difference (gaussianJetPoint parameter)

def fullRescaledMomentumPrincipal (metricReference metricDifference : TensorField)
    (tensor tensorDifference : TensorField) (left right : ℝ)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) (index : SpatialIndex) : ℝ :=
  (∑ first, ∑ second, (fullRescaledMetric metricReference metricDifference parameter)⁻¹ first second *
    fullRescaledMomentumFirst tensor tensorDifference left right parameter first second index) +
  (parameter.2.1 * deriv (CollarConstraint.gaussianMomentumCutoff left right) parameter.2.1) *
    fullReferenceNormalQuotient metricReference tensorDifference (gaussianJetPoint parameter) index -
  (CollarConstraint.gaussianSmoothingCutoff parameter.2.1 *
    deriv (CollarConstraint.gaussianMomentumCutoff left right) parameter.2.1) *
    fullInverseRowCorrection (metricReference (gaussianJetPoint parameter))
      (fullRescaledMetric metricReference metricDifference parameter)
      (metricDifference (gaussianJetPoint parameter))
      (tensorDifference (gaussianJetPoint parameter)) index

def fullRescaledMomentumVector (metricReference metricDifference : TensorField)
    (tensor tensorDifference : TensorField) (left right : ℝ)
    (parameter : ℝ × ℝ × ℝ × SurfacePoint) : SpatialIndex → ℝ :=
  fullDivergenceFromPrincipal (fullRescaledMetric metricReference metricDifference parameter)
    (fullRescaledMetricFirst metricReference metricDifference parameter)
    (gaussianRescaledMomentum tensor tensorDifference left right parameter)
    (fullRescaledMomentumPrincipal metricReference metricDifference tensor tensorDifference left right parameter)

theorem fullRescaledMomentumFirst_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (left right : ℝ) (direction : SpatialIndex) :
    ContDiff ℝ ∞ (fullRescaledMomentumFirst reference difference left right · direction) :=
  ((full_tensorPartial_smooth reference hreference direction).comp gaussianJetPoint_contDiff).add
    (((CollarConstraint.gaussianMomentumCutoff_smooth left right).comp contDiff_snd.fst).smul
      ((full_tensorPartial_smooth difference hdifference direction).comp gaussianJetPoint_contDiff))

theorem fullRescaledMomentumPrincipal_continuousAt (metricReference metricDifference : TensorField)
    (tensor tensorDifference : TensorField)
    (hmetricReference : ContDiff ℝ ∞ metricReference)
    (hmetricDifference : ContDiff ℝ ∞ metricDifference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceDet : ∀ point, (metricReference point).det ≠ 0)
    (left right : ℝ) (parameter : ℝ × ℝ × ℝ × SurfacePoint)
    (hmetricDet : (fullRescaledMetric metricReference metricDifference parameter).det ≠ 0) :
    ContinuousAt (fullRescaledMomentumPrincipal metricReference metricDifference tensor tensorDifference left right)
      parameter := by
  have hmetric := (fullRescaledMetric_contDiff metricReference metricDifference
    hmetricReference hmetricDifference).continuous
  have hinverse : ContinuousAt
      (fun parameter => (fullRescaledMetric metricReference metricDifference parameter)⁻¹) parameter := by
    apply (continuousAt_matrix_inv _ ?_).comp hmetric.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hmetricDet
  have hreferenceInverse : Continuous (fun point => (metricReference point)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro point
    apply (continuousAt_matrix_inv _ ?_).comp hmetricReference.continuous.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hreferenceDet point)
  have hfirst : ContDiff ℝ ∞ (fullRescaledMomentumFirst tensor tensorDifference left right) := by
    apply contDiff_pi.mpr
    intro direction
    exact fullRescaledMomentumFirst_contDiff tensor tensorDifference htensor htensorDifference left right direction
  have hquotient := (fullReferenceNormalQuotient_contDiff metricReference tensorDifference
    hmetricReference htensorDifference hreferenceDet).continuous.comp gaussianJetPoint_contDiff.continuous
  have hmetricDifferenceValue := hmetricDifference.continuous.comp gaussianJetPoint_contDiff.continuous
  have htensorDifferenceValue := htensorDifference.continuous.comp gaussianJetPoint_contDiff.continuous
  have hreferenceValue := hreferenceInverse.comp gaussianJetPoint_contDiff.continuous
  have hcutoff := CollarConstraint.gaussianSmoothingCutoff_smooth.continuous
  have hmomentumCutoffDerivative := (contDiff_infty_iff_deriv.mp
    (CollarConstraint.gaussianMomentumCutoff_smooth left right)).2.continuous
  apply continuousAt_pi.mpr
  intro i
  have htime : Continuous (fun p : ℝ × ℝ × ℝ × SurfacePoint => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hw := (hmomentumCutoffDerivative.comp htime)
  have hm := (hcutoff.comp htime)
  have hp := (hinverse.mul hmetricDifferenceValue.continuousAt).mul hreferenceValue.continuousAt
  have hq := ((continuous_apply i).comp hquotient).continuousAt (x := parameter)
  have ha : ContinuousAt (fun p => ∑ j, ∑ k, (fullRescaledMetric metricReference metricDifference p)⁻¹ j k *
      fullRescaledMomentumFirst tensor tensorDifference left right p j k i) parameter := by
    refine seamJetSum (fun j => ?_)
    refine seamJetSum (fun k => ?_)
    exact (seamEntry hinverse j k).mul (seamFirst hfirst.continuous.continuousAt j k i)
  have hb : ContinuousAt (fun p => fullInverseRowCorrection (metricReference (gaussianJetPoint p))
      (fullRescaledMetric metricReference metricDifference p) (metricDifference (gaussianJetPoint p))
      (tensorDifference (gaussianJetPoint p)) i) parameter := by
    unfold fullInverseRowCorrection
    refine seamJetSum (fun j => ?_)
    exact (seamEntry hp 0 j).mul (seamEntry htensorDifferenceValue.continuousAt j i)
  exact (ha.add ((htime.mul hw).continuousAt.mul hq)).sub ((hm.mul hw).continuousAt.mul hb)

theorem fullRescaledMomentumVector_continuousAt (metricReference metricDifference : TensorField)
    (tensor tensorDifference : TensorField)
    (hmetricReference : ContDiff ℝ ∞ metricReference)
    (hmetricDifference : ContDiff ℝ ∞ metricDifference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceDet : ∀ point, (metricReference point).det ≠ 0)
    (left right : ℝ) (parameter : ℝ × ℝ × ℝ × SurfacePoint)
    (hmetricDet : (fullRescaledMetric metricReference metricDifference parameter).det ≠ 0) :
    ContinuousAt (fullRescaledMomentumVector metricReference metricDifference tensor tensorDifference left right)
      parameter := by
  have hmetric := (fullRescaledMetric_contDiff metricReference metricDifference
    hmetricReference hmetricDifference).continuous
  have hinverse : ContinuousAt
      (fun parameter => (fullRescaledMetric metricReference metricDifference parameter)⁻¹) parameter := by
    apply (continuousAt_matrix_inv _ ?_).comp hmetric.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hmetricDet
  have hfirst : ContDiff ℝ ∞ (fullRescaledMetricFirst metricReference metricDifference) := by
    apply contDiff_pi.mpr
    intro direction
    exact fullRescaledMetricFirst_contDiff metricReference metricDifference hmetricReference hmetricDifference direction
  have hprincipal := fullRescaledMomentumPrincipal_continuousAt metricReference metricDifference tensor tensorDifference
    hmetricReference hmetricDifference htensor htensorDifference hreferenceDet left right parameter hmetricDet
  have htensorValue := (gaussianRescaledMomentum_contDiff tensor tensorDifference
    htensor htensorDifference left right).continuous
  exact seamLowerTerms hinverse hfirst.continuous.continuousAt htensorValue.continuousAt hprincipal

theorem fullRescaledMomentumVector_actual (metricReference metricDifference : TensorField)
    (tensor tensorDifference : TensorField)
    (hmetricReference : ContDiff ℝ ∞ metricReference)
    (hmetricDifference : ContDiff ℝ ∞ metricDifference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceDet : ∀ point, (metricReference point).det ≠ 0)
    (hrow : ∀ point row, (metricReference (leafInclusion 0 point))⁻¹ 0 row =
      if row = 0 then 1 else 0)
    (hmatch : ∀ point index, tensorDifference (leafInclusion 0 point) 0 index = 0)
    (left right scale time : ℝ) (hscale : scale ≠ 0) (point : SurfacePoint)
    (hmetricDet : (fullSmoothedMetric metricReference metricDifference scale (leafInclusion time point)).det ≠ 0)
    (index : SpatialIndex) :
    let parameter := (scale⁻¹, scale * time,
      deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point)
    fullRescaledMomentumVector metricReference metricDifference tensor tensorDifference left right parameter index =
      tensorDivergence (fullSmoothedMetric metricReference metricDifference scale)
        (gaussianSmoothedMomentum tensor tensorDifference left right scale) (leafInclusion time point) index := by
  let parameter := (scale⁻¹, scale * time,
    deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point)
  have hpoint : gaussianJetPoint parameter = leafInclusion time point := by
    change leafInclusion (scale⁻¹ * (scale * time)) point = _
    rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
  obtain ⟨hmetric, hmetricFirst, _⟩ := fullRescaledMetricJets_actual metricReference metricDifference
    hmetricReference hmetricDifference scale hscale time point
  have htensorValue : gaussianRescaledMomentum tensor tensorDifference left right parameter =
      gaussianSmoothedMomentum tensor tensorDifference left right scale (leafInclusion time point) := by
    simp only [gaussianRescaledMomentum, gaussianSmoothedMomentum, parameter, hpoint, leafInclusion_zero]
  have hregularFirst : fullRescaledMomentumFirst tensor tensorDifference left right parameter =
      (fun direction => tensorPartialDerivative direction tensor (leafInclusion time point) +
        CollarConstraint.gaussianMomentumCutoff left right (scale * time) •
          tensorPartialDerivative direction tensorDifference (leafInclusion time point)) := by
    funext direction
    simp only [fullRescaledMomentumFirst, hpoint, parameter]
  have hquotient (column : SpatialIndex) : time *
      fullReferenceNormalQuotient metricReference tensorDifference (leafInclusion time point) column =
      fullNormalRowContraction (metricReference (leafInclusion time point))
        (tensorDifference (leafInclusion time point)) column := by
    simpa only [leafInclusion_zero] using fullReferenceNormalQuotient_identity metricReference tensorDifference
      hmetricReference htensorDifference hreferenceDet hrow hmatch (leafInclusion time point) column
  have hmetricPoint : fullSmoothedMetric metricReference metricDifference scale (leafInclusion time point) =
      metricReference (leafInclusion time point) +
        (scale⁻¹ * CollarConstraint.gaussianSmoothingCutoff (scale * time)) •
          metricDifference (leafInclusion time point) := by
    simp only [fullSmoothedMetric,leafInclusion_zero]
    rfl
  have hcorrection := fullScaledNormalRowContraction (metricReference (leafInclusion time point))
    (metricDifference (leafInclusion time point)) (tensorDifference (leafInclusion time point))
    (fullReferenceNormalQuotient metricReference tensorDifference (leafInclusion time point)) scale time
    (CollarConstraint.gaussianSmoothingCutoff (scale * time))
    (deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * time)) hscale
    (hreferenceDet _) (by simpa only [← hmetricPoint] using hmetricDet) hquotient index
  have hcorrectionActual :
      (scale * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * time)) *
          fullNormalRowContraction (fullSmoothedMetric metricReference metricDifference scale
            (leafInclusion time point)) (tensorDifference (leafInclusion time point)) index =
        ((scale * time) * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * time)) *
          fullReferenceNormalQuotient metricReference tensorDifference (leafInclusion time point) index -
        (CollarConstraint.gaussianSmoothingCutoff (scale * time) *
          deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * time)) *
          fullInverseRowCorrection (metricReference (leafInclusion time point))
            (fullSmoothedMetric metricReference metricDifference scale (leafInclusion time point))
            (metricDifference (leafInclusion time point)) (tensorDifference (leafInclusion time point)) index := by
    simpa only [← hmetricPoint] using hcorrection
  have hprincipal : fullRescaledMomentumPrincipal metricReference metricDifference tensor tensorDifference
      left right parameter index =
      (∑ first, ∑ second,
        (fullSmoothedMetric metricReference metricDifference scale (leafInclusion time point))⁻¹ first second *
          fullRescaledMomentumFirst tensor tensorDifference left right parameter first second index) +
      (scale * deriv (CollarConstraint.gaussianMomentumCutoff left right) (scale * time)) *
        fullNormalRowContraction (fullSmoothedMetric metricReference metricDifference scale
          (leafInclusion time point)) (tensorDifference (leafInclusion time point)) index := by
    unfold fullRescaledMomentumPrincipal
    rw [hmetric, hpoint, hcorrectionActual]
    ring
  dsimp only
  unfold fullRescaledMomentumVector
  rw [hmetric, funext hmetricFirst, htensorValue]
  unfold fullDivergenceFromPrincipal
  rw [hprincipal, fullSmoothedMomentum_divergence _ tensor tensorDifference htensor htensorDifference,
    fullTensorDivergenceJet_eq_principal]
  unfold fullDivergenceFromPrincipal
  rw [hregularFirst]
  simp only [leafInclusion_zero]
  ring

end

end JSPPenrose.CollarCoordinates
