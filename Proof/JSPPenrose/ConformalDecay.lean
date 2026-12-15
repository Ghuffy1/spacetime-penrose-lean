module

public import JSPPenrose.DecayPowers

/-!
The conformal initial data preserve the required differentiated end decay
when the positive factor approaches one with the corresponding two
derivatives. The coordinate identities use the actual transformed data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalarInCoordinates_contDiffAt (endChart : AsymptoticEnd M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (fun coordinate => function (endChart.chart.symm coordinate)) point := by
  have hinverse := endChart.inverse_smooth.contMDiffAt (endChart.chart.open_target.mem_nhds hpoint)
  exact (hsmooth.contMDiffAt.comp point hinverse).contDiffAt

theorem conformal_metric_decay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (rate : ℝ) (hrate : 0 ≤ rate)
    (hmetric : TensorDecay 2 rate (fun point => endChart.metricInCoordinates data point - 1))
    (hfactor : DerivativeDecay 2 rate (fun point => factor (endChart.chart.symm point) - 1)) :
    TensorDecay 2 rate
      (fun point => endChart.metricInCoordinates (data.conformal factor hsmooth hpositive) point - 1) := by
  let coordinateFactor := fun point => factor (endChart.chart.symm point)
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 coordinateFactor point := by
    apply (endChart.scalarInCoordinates_contDiffAt factor hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, Set.mem_ofPred_eq] using hpoint
  have hmetricSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 (endChart.metricInCoordinates data) point := by
    apply (endChart.metricInCoordinates_contDiffAt data _).of_le (by simp)
    simpa only [endChart.chart_target, Set.mem_ofPred_eq] using hpoint
  have hmetricDecay : DerivativeDecay 2 rate (fun point => endChart.metricInCoordinates data point - 1) :=
    hmetric
  have hmetricBounded : DerivativeDecay 2 0 (endChart.metricInCoordinates data) := by
    simpa only [sub_add_cancel] using hmetricDecay.add_const_of_nonneg hrate (1 : CovariantTensor)
      endChart.radius (fun point hpoint => (hmetricSmooth point hpoint).sub contDiffAt_const)
  have hpower := hfactor.pow_sub_one hrate endChart.radius hfactorSmooth 4
  have hproduct : DerivativeDecay 2 rate (fun point =>
      (coordinateFactor point ^ 4 - 1) • endChart.metricInCoordinates data point) := by
    simpa only [add_zero] using hpower.smul hmetricBounded endChart.radius
      (fun point hpoint => ((hfactorSmooth point hpoint).pow 4).sub contDiffAt_const) hmetricSmooth
  have hsum := hproduct.add hmetricDecay endChart.radius
    (fun point hpoint => (((hfactorSmooth point hpoint).pow 4).sub contDiffAt_const).smul
      (hmetricSmooth point hpoint))
    (fun point hpoint => (hmetricSmooth point hpoint).sub contDiffAt_const)
  have hequal :
      (fun point => endChart.metricInCoordinates (data.conformal factor hsmooth hpositive) point - 1) =
        (fun point => (coordinateFactor point ^ 4 - 1) • endChart.metricInCoordinates data point) +
          (fun point => endChart.metricInCoordinates data point - 1) := by
    funext point
    rw [endChart.conformal_metricInCoordinates]
    change coordinateFactor point ^ 4 • endChart.metricInCoordinates data point - 1 = _
    simp only [Pi.add_apply]
    module
  rw [tensorDecay_iff_derivativeDecay, hequal]
  exact hsum

theorem conformal_tensor_decay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (rate : ℝ) (hrate : 0 ≤ rate)
    (htensor : TensorDecay 1 (rate + 1) (endChart.tensorInCoordinates data))
    (hfactor : DerivativeDecay 2 rate (fun point => factor (endChart.chart.symm point) - 1)) :
    TensorDecay 1 (rate + 1) (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) := by
  let coordinateFactor := fun point => factor (endChart.chart.symm point)
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 coordinateFactor point := by
    apply (endChart.scalarInCoordinates_contDiffAt factor hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, Set.mem_ofPred_eq] using hpoint
  have htensorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 (endChart.tensorInCoordinates data) point := by
    apply (endChart.tensorInCoordinates_contDiffAt data _).of_le (by simp)
    simpa only [endChart.chart_target, Set.mem_ofPred_eq] using hpoint
  have hfactorOne : DerivativeDecay 1 rate (fun point => coordinateFactor point - 1) :=
    hfactor.mono_order (by norm_num)
  have hpower := hfactorOne.pow_sub_one hrate endChart.radius hfactorSmooth 2
  have hpowerBounded : DerivativeDecay 1 0 (fun point => coordinateFactor point ^ 2) := by
    simpa only [sub_add_cancel] using hpower.add_const_of_nonneg hrate (1 : ℝ) endChart.radius
      (fun point hpoint => ((hfactorSmooth point hpoint).pow 2).sub contDiffAt_const)
  have htensorDecay : DerivativeDecay 1 (rate + 1) (endChart.tensorInCoordinates data) := htensor
  rw [tensorDecay_iff_derivativeDecay]
  change DerivativeDecay 1 (rate + 1)
    (fun point => coordinateFactor point ^ 2 • endChart.tensorInCoordinates data point)
  simpa only [zero_add] using hpowerBounded.smul htensorDecay endChart.radius
    (fun point hpoint => (hfactorSmooth point hpoint).pow 2) htensorSmooth

theorem hasRequiredDecay_conformal (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (hdecay : endChart.HasRequiredDecay data)
    (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    endChart.HasRequiredDecay (data.conformal factor hsmooth hpositive) := by
  obtain ⟨originalRate, horiginalRate, hmetric, htensor⟩ := hdecay
  let rate := min originalRate factorRate
  have hrate : 1 / 2 < rate := lt_min horiginalRate hfactorRate
  have hmetricDecay : DerivativeDecay 2 originalRate
      (fun point => endChart.metricInCoordinates data point - 1) := hmetric
  have htensorDecay : DerivativeDecay 1 (originalRate + 1) (endChart.tensorInCoordinates data) := htensor
  have hfactorDecay : DerivativeDecay 2 rate (fun point => factor (endChart.chart.symm point) - 1) :=
    hfactor.mono_rate (min_le_right _ _)
  refine ⟨rate, hrate, ?_, ?_⟩
  · exact endChart.conformal_metric_decay data factor hsmooth hpositive rate (by linarith)
      (hmetricDecay.mono_rate (min_le_left _ _)) hfactorDecay
  · exact endChart.conformal_tensor_decay data factor hsmooth hpositive rate (by linarith)
      (htensorDecay.mono_rate (by dsimp [rate]; linarith [min_le_left originalRate factorRate])) hfactorDecay

theorem factorInCoordinates_tendsto_one (endChart : AsymptoticEnd M) (factor : M → ℝ)
    {order : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (hfactor : DerivativeDecay order rate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun point => factor (endChart.chart.symm point)) (cocompact SpatialPoint) (𝓝 1) := by
  have h := (hfactor.tendsto_zero hrate).add_const 1
  simpa only [sub_add_cancel, zero_add] using h

variable [T2Space M] [ConnectedSpace M]

theorem isComplete_conformal_of_factorDecay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) {order : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (hfactor : DerivativeDecay order rate (fun point => factor (endChart.chart.symm point) - 1))
    (hcomplete : data.IsComplete) : (data.conformal factor hsmooth hpositive).IsComplete :=
  endChart.isComplete_conformal_of_coordinate_limit data hdecay hcore factor hsmooth hpositive
    (endChart.factorInCoordinates_tendsto_one factor hrate hfactor) hcomplete

end

end JSPPenrose.AsymptoticEnd
