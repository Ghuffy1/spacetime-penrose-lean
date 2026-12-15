import JSPPenrose.FullMetricRescaledMomentum
import Mathlib.Tactic.FunProp

/-!
The actual constraints of the full interpolated metric and reconstructed
tensor. The scalar curvature gain is separated from a continuous finite-jet
remainder, including the inverse-row momentum contribution.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 430000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullRegularEnergyJet (metric : CovariantTensor)
    (firstJet : SpatialIndex → CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor) (momentumTensor : CovariantTensor) : ℝ :=
  (metricScalarCurvatureJet metric firstJet secondJet +
    fullTensorTrace metric (fullReconstructedTensor metric momentumTensor) ^ 2 -
    fullTensorNormSquare metric (fullReconstructedTensor metric momentumTensor)) / 2

def fullCovectorNormSquare (metric : CovariantTensor) (covector : SpatialIndex → ℝ) : ℝ :=
  ∑ first, ∑ second, metric⁻¹ first second * covector first * covector second

def fullRegularMarginJet (metric : CovariantTensor)
    (firstJet : SpatialIndex → CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor)
    (momentumTensor : CovariantTensor) (momentumFirst : SpatialIndex → CovariantTensor) : ℝ :=
  fullRegularEnergyJet metric firstJet secondJet momentumTensor -
    Real.sqrt (fullCovectorNormSquare metric
      (fullTensorDivergenceJet metric firstJet momentumTensor momentumFirst))

theorem fullRegularMarginJet_actual (metric momentumTensor : TensorField)
    (point : SpatialPoint) (hmetric : ContDiffAt ℝ ∞ metric point)
    (htensor : ContDiffAt ℝ ∞ momentumTensor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other, (metric other).IsSymm) :
    fullRegularMarginJet (metric point) (fun direction => tensorPartialDerivative direction metric point)
      (fun first second => tensorPartialDerivative first (tensorPartialDerivative second metric) point)
      (momentumTensor point) (fun direction => tensorPartialDerivative direction momentumTensor point) =
      energyDensity metric (fullInverseTraceReversal metric momentumTensor) point -
        Real.sqrt (momentumNormSq metric (fullInverseTraceReversal metric momentumTensor) point) := by
  have hmomentum (index : SpatialIndex) := fullInverseTraceReversal_momentum
    metric momentumTensor point hmetric htensor hdet hsymmetric index
  rw [energyDensity, coordinateScalarCurvature_eq_metricJet hmetric hdet]
  simp only [fullRegularMarginJet, fullRegularEnergyJet, fullCovectorNormSquare,
    momentumNormSq, hmomentum, tensorDivergence_eq_fullJet, tensorTrace, tensorNormSq,
    fullTensorTrace, fullTensorNormSquare, fullInverseTraceReversal]

theorem fullRegularEnergyJet_continuousAt {X : Type*} [TopologicalSpace X]
    {point : X} {metric : X → CovariantTensor} {firstJet : X → SpatialIndex → CovariantTensor}
    {secondJet : X → SpatialIndex → SpatialIndex → CovariantTensor}
    {tensor : X → CovariantTensor}
    (hmetric : ContinuousAt metric point) (hfirst : ContinuousAt firstJet point)
    (hsecond : ContinuousAt secondJet point) (htensor : ContinuousAt tensor point)
    (hdet : (metric point).det ≠ 0) :
    ContinuousAt (fun other => fullRegularEnergyJet (metric other) (firstJet other)
      (secondJet other) (tensor other)) point := by
  have hinverse : ContinuousAt (fun other => (metric other)⁻¹) point := by
    apply (continuousAt_matrix_inv _ ?_).comp hmetric
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hT : ContinuousAt (fun x => fullReconstructedTensor (metric x) (tensor x)) point :=
    htensor.sub (((seamTrace hinverse htensor).div_const (2:ℝ)).smul hmetric)
  exact (((seamScalar hinverse hfirst hsecond).add ((seamTrace hinverse hT).pow 2)).sub
    (seamNorm hinverse hT)).div_const (2:ℝ)

theorem seamCovectorNorm {X : Type*} [TopologicalSpace X] {point : X} {metric : X → CovariantTensor}
    {v : X → SpatialIndex → ℝ} (hi : ContinuousAt (fun x => (metric x)⁻¹) point)
    (hv : ContinuousAt v point) :
    ContinuousAt (fun x => fullCovectorNormSquare (metric x) (v x)) point := by
  unfold fullCovectorNormSquare
  refine seamJetSum (fun i => ?_)
  refine seamJetSum (fun j => ?_)
  exact ((seamEntry hi i j).mul ((continuous_apply i).continuousAt.comp hv)).mul
    ((continuous_apply j).continuousAt.comp hv)

theorem fullRegularMarginJet_continuousAt {X : Type*} [TopologicalSpace X]
    {point : X} {metric : X → CovariantTensor} {firstJet : X → SpatialIndex → CovariantTensor}
    {secondJet : X → SpatialIndex → SpatialIndex → CovariantTensor}
    {tensor : X → CovariantTensor} {tensorFirst : X → SpatialIndex → CovariantTensor}
    (hmetric : ContinuousAt metric point) (hfirst : ContinuousAt firstJet point)
    (hsecond : ContinuousAt secondJet point) (htensor : ContinuousAt tensor point)
    (htensorFirst : ContinuousAt tensorFirst point) (hdet : (metric point).det ≠ 0) :
    ContinuousAt (fun other => fullRegularMarginJet (metric other) (firstJet other)
      (secondJet other) (tensor other) (tensorFirst other)) point := by
  have hinverse : ContinuousAt (fun other => (metric other)⁻¹) point := by
    apply (continuousAt_matrix_inv _ ?_).comp hmetric
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have he := fullRegularEnergyJet_continuousAt hmetric hfirst hsecond htensor hdet
  have hd := seamDivergence hinverse hfirst htensor htensorFirst
  exact he.sub (seamCovectorNorm hinverse hd).sqrt

def fullRescaledRegularMargin (metricReference metricDifference tensor tensorDifference : TensorField)
    (left right : ℝ) (parameter : ℝ × ℝ × ℝ × SurfacePoint) : ℝ :=
  fullRegularEnergyJet (fullRescaledMetric metricReference metricDifference parameter)
      (fullRescaledMetricFirst metricReference metricDifference parameter)
      (fullRescaledMetricSecond metricReference metricDifference parameter)
      (gaussianRescaledMomentum tensor tensorDifference left right parameter) -
    Real.sqrt (fullCovectorNormSquare (fullRescaledMetric metricReference metricDifference parameter)
      (fullRescaledMomentumVector metricReference metricDifference tensor tensorDifference left right parameter))

theorem fullRescaledRegularMargin_continuousAt (metricReference metricDifference tensor tensorDifference : TensorField)
    (hmetricReference : ContDiff ℝ ∞ metricReference)
    (hmetricDifference : ContDiff ℝ ∞ metricDifference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceDet : ∀ point, (metricReference point).det ≠ 0)
    (left right : ℝ) (parameter : ℝ × ℝ × ℝ × SurfacePoint)
    (hmetricDet : (fullRescaledMetric metricReference metricDifference parameter).det ≠ 0) :
    ContinuousAt (fullRescaledRegularMargin metricReference metricDifference tensor tensorDifference left right)
      parameter := by
  have hmetric := (fullRescaledMetric_contDiff metricReference metricDifference
    hmetricReference hmetricDifference).continuous
  have hfirst : ContDiff ℝ ∞ (fullRescaledMetricFirst metricReference metricDifference) := by
    apply contDiff_pi.mpr
    intro direction
    exact fullRescaledMetricFirst_contDiff metricReference metricDifference hmetricReference hmetricDifference direction
  have hsecond : ContDiff ℝ ∞ (fullRescaledMetricSecond metricReference metricDifference) := by
    apply contDiff_pi.mpr
    intro first
    apply contDiff_pi.mpr
    intro second
    exact fullRescaledMetricSecond_contDiff metricReference metricDifference hmetricReference hmetricDifference first second
  have htensorValue := (gaussianRescaledMomentum_contDiff tensor tensorDifference
    htensor htensorDifference left right).continuous
  have henergy := fullRegularEnergyJet_continuousAt hmetric.continuousAt
    hfirst.continuous.continuousAt hsecond.continuous.continuousAt htensorValue.continuousAt hmetricDet
  have hmomentum := fullRescaledMomentumVector_continuousAt metricReference metricDifference tensor tensorDifference
    hmetricReference hmetricDifference htensor htensorDifference hreferenceDet left right parameter hmetricDet
  have hinverse : ContinuousAt
      (fun parameter => (fullRescaledMetric metricReference metricDifference parameter)⁻¹) parameter := by
    apply (continuousAt_matrix_inv _ ?_).comp hmetric.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hmetricDet
  have hnorm : ContinuousAt (fun parameter => fullCovectorNormSquare
      (fullRescaledMetric metricReference metricDifference parameter)
      (fullRescaledMomentumVector metricReference metricDifference tensor tensorDifference left right parameter)) parameter := by
    exact seamCovectorNorm hinverse hmomentum
  exact henergy.sub (Real.continuous_sqrt.continuousAt.comp hnorm)

theorem fullRescaledRegularMargin_actual_constraints
    (metricReference metricDifference tensor tensorDifference : TensorField)
    (hmetricReference : ContDiff ℝ ∞ metricReference)
    (hmetricDifference : ContDiff ℝ ∞ metricDifference)
    (htensor : ContDiff ℝ ∞ tensor) (htensorDifference : ContDiff ℝ ∞ tensorDifference)
    (hreferenceSymmetric : ∀ point, (metricReference point).IsSymm)
    (hdifferenceSymmetric : ∀ point, (metricDifference point).IsSymm)
    (hreferenceDet : ∀ point, (metricReference point).det ≠ 0)
    (hrow : ∀ point row, (metricReference (leafInclusion 0 point))⁻¹ 0 row = if row = 0 then 1 else 0)
    (hmatch : ∀ point index, tensorDifference (leafInclusion 0 point) 0 index = 0)
    (left right scale time : ℝ) (hscale : scale ≠ 0) (point : SurfacePoint)
    (hmetricDet : (fullSmoothedMetric metricReference metricDifference scale (leafInclusion time point)).det ≠ 0) :
    let parameter := (scale⁻¹, scale * time,
      deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point)
    let metric := fullSmoothedMetric metricReference metricDifference scale
    let momentum := gaussianSmoothedMomentum tensor tensorDifference left right scale
    let actual := fullInverseTraceReversal metric momentum
    energyDensity metric actual (leafInclusion time point) -
      Real.sqrt (momentumNormSq metric actual (leafInclusion time point)) =
      fullRescaledRegularMargin metricReference metricDifference tensor tensorDifference left right parameter -
        (scale * deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * time)) *
          fullNormalTrace (metric (leafInclusion time point)) (metricDifference (leafInclusion time point)) / 2 := by
  let parameter := (scale⁻¹, scale * time,
    deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point)
  let metric := fullSmoothedMetric metricReference metricDifference scale
  let momentum := gaussianSmoothedMomentum tensor tensorDifference left right scale
  let actual := fullInverseTraceReversal metric momentum
  obtain ⟨hmetric, hfirst, hsecond⟩ := fullRescaledMetricJets_actual metricReference metricDifference
    hmetricReference hmetricDifference scale hscale time point
  have hpoint : gaussianJetPoint parameter = leafInclusion time point := by
    change leafInclusion (scale⁻¹ * (scale * time)) point = _
    rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
  have htensorValue : gaussianRescaledMomentum tensor tensorDifference left right parameter =
      momentum (leafInclusion time point) := by
    simp only [gaussianRescaledMomentum, momentum, gaussianSmoothedMomentum, parameter, hpoint, leafInclusion_zero]
  have hmomentum (index : SpatialIndex) : momentumDensity metric actual (leafInclusion time point) index =
      fullRescaledMomentumVector metricReference metricDifference tensor tensorDifference left right parameter index := by
    rw [fullInverseTraceReversal_momentum metric momentum (leafInclusion time point)
      (fullSmoothedMetric_contDiff metricReference metricDifference hmetricReference hmetricDifference scale).contDiffAt
      (gaussianSmoothedMomentum_contDiff tensor tensorDifference htensor htensorDifference left right scale).contDiffAt
      hmetricDet (fullSmoothedMetric_symmetric metricReference metricDifference hreferenceSymmetric hdifferenceSymmetric scale) index]
    exact (fullRescaledMomentumVector_actual metricReference metricDifference tensor tensorDifference
      hmetricReference hmetricDifference htensor htensorDifference hreferenceDet hrow hmatch
      left right scale time hscale point hmetricDet index).symm
  have hnorm : momentumNormSq metric actual (leafInclusion time point) =
      fullCovectorNormSquare (metric (leafInclusion time point))
        (fullRescaledMomentumVector metricReference metricDifference tensor tensorDifference left right parameter) := by
    simp only [momentumNormSq, fullCovectorNormSquare, hmomentum]
  change energyDensity metric actual (leafInclusion time point) - Real.sqrt
      (momentumNormSq metric actual (leafInclusion time point)) = _
  rw [hnorm]
  unfold fullRescaledRegularMargin fullRegularEnergyJet
  rw [hmetric, funext hfirst, funext (fun first => funext (hsecond first)), htensorValue]
  unfold energyDensity tensorTrace tensorNormSq fullTensorTrace fullTensorNormSquare
  rw [fullSmoothedMetric_scalarCurvature metricReference metricDifference hmetricReference hmetricDifference
    hreferenceSymmetric hdifferenceSymmetric scale hscale (leafInclusion time point) hmetricDet]
  simp only [actual, fullInverseTraceReversal, metric, parameter, leafInclusion_zero]
  ring

end

end JSPPenrose.CollarCoordinates
