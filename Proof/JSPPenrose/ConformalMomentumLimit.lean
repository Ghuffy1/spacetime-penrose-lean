module

public import JSPPenrose.ConformalMomentumFlux

/-!
The conformal momentum-flux difference tends to zero under the original
decay and two-derivative decay of the factor. Existing ADM momentum limits
therefore transfer to the transformed data with the same values.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_conformal_momentumFlux_difference_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    ∃ exponent > (2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ → ∀ index : SpatialIndex,
        ‖momentumFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
            (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index point -
          momentumFluxIntegrand (endChart.metricInCoordinates data)
            (endChart.tensorInCoordinates data) index point‖ ≤ constant * ‖point‖ ^ (-exponent) := by
  obtain ⟨metricRadius, _, hmetric⟩ := endChart.exists_radius_metric_norm_bound data hdecay
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
    apply (endChart.scalarInCoordinates_contDiffAt factor hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
  have hpower := hfactor.pow_sub_one (by linarith) endChart.radius hfactorSmooth 2
  obtain ⟨factorConstant, hfactorConstant, factorRadius, _, hfactorBound⟩ := hpower
  obtain ⟨originalRate, horiginalRate, _, htensor⟩ := hdecay
  obtain ⟨tensorConstant, htensorConstant, tensorRadius, _, htensorBound⟩ := htensor
  let radius := max endChart.radius (max metricRadius (max inverseRadius (max factorRadius tensorRadius)))
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  have hrmetric : metricRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrinverse : inverseRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrfactor : factorRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hrtensor : tensorRadius ≤ radius :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨factorRate + originalRate + 1, by linarith, 111 * factorConstant * tensorConstant,
    by positivity, radius, endChart.radius_pos.trans_le hrend, hrend, ?_⟩
  intro point hpoint index
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hrend.trans_lt hpoint
  have hnorm : 0 < ‖point‖ := endChart.radius_pos.trans (hrend.trans_lt hpoint)
  have hfactorValue : ‖factor (endChart.chart.symm point) ^ 2 - 1‖ ≤
      factorConstant * ‖point‖ ^ (-factorRate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hfactorBound 0 (by norm_num) point (hrfactor.trans_lt hpoint)
  have htensorValue : ‖endChart.tensorInCoordinates data point‖ ≤
      tensorConstant * ‖point‖ ^ (-(originalRate + 1)) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      htensorBound 0 (by norm_num) point (hrtensor.trans_lt hpoint)
  have hfluxValue : ‖momentumFluxIntegrand (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) index point‖ ≤
      111 * (tensorConstant * ‖point‖ ^ (-(originalRate + 1))) :=
    (norm_momentumFluxIntegrand_le _ _ point hnorm (hmetric point (hrmetric.trans_lt hpoint))
      (hinverse point (hrinverse.trans_lt hpoint)) index).trans
        (mul_le_mul_of_nonneg_left htensorValue (by norm_num))
  have hdifference :
      momentumFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
          (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index point -
        momentumFluxIntegrand (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index point =
      (factor (endChart.chart.symm point) ^ 2 - 1) *
        momentumFluxIntegrand (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index point := by
    rw [endChart.conformal_momentumFluxIntegrand data factor hsmooth hpositive htarget]
    ring
  rw [hdifference, norm_mul]
  calc
    _ ≤ (factorConstant * ‖point‖ ^ (-factorRate)) *
        (111 * (tensorConstant * ‖point‖ ^ (-(originalRate + 1)))) :=
      mul_le_mul hfactorValue hfluxValue (norm_nonneg _)
        (mul_nonneg hfactorConstant.le (Real.rpow_nonneg (norm_nonneg point) _))
    _ = (111 * factorConstant * tensorConstant) *
        (‖point‖ ^ (-factorRate) * ‖point‖ ^ (-(originalRate + 1))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hnorm]
      congr 2
      ring

theorem conformal_admMomentumFlux_sub_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (index : SpatialIndex) :
    Tendsto (fun radius =>
      admMomentumFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
          (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index radius -
        admMomentumFlux (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index radius)
      atTop (𝓝 0) := by
  obtain ⟨exponent, hexponent, constant, _, radius, hradius, hrend, hbound⟩ :=
    endChart.exists_conformal_momentumFlux_difference_decay data factor hsmooth hpositive hdecay
      factorRate hfactorRate hfactor
  let difference := fun point =>
    momentumFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
        (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index point -
      momentumFluxIntegrand (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index point
  have hraw := coordinateSphereIntegral_tendsto_zero_of_power_decay difference exponent constant radius
    hexponent hradius (fun point hpoint => hbound point hpoint index)
  have hnewContinuous : ContinuousOn
      (momentumFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
        (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index)
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target] using
      endChart.momentumFluxIntegrand_continuousOn (data.conformal factor hsmooth hpositive) index
  have holdContinuous : ContinuousOn
      (momentumFluxIntegrand (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index)
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target] using endChart.momentumFluxIntegrand_continuousOn data index
  have hequal : (fun radius =>
      admMomentumFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
          (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index radius -
        admMomentumFlux (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index radius) =ᶠ[atTop]
      (fun radius => coordinateSphereIntegral radius difference / (8 * Real.pi)) := by
    filter_upwards [eventually_gt_atTop radius] with r hr
    have hrpositive : 0 < r := hradius.trans hr
    unfold admMomentumFlux
    rw [← sub_div, ← coordinateSphereIntegral_sub r _ _
      (integrable_on_coordinateSphere hnewContinuous hrpositive (hrend.trans_lt hr))
      (integrable_on_coordinateSphere holdContinuous hrpositive (hrend.trans_lt hr))]
  simpa only [zero_div] using (hraw.div_const (8 * Real.pi)).congr' hequal.symm

theorem conformal_admMomentum_limit (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (index : SpatialIndex) (momentum : ℝ)
    (hlimit : Tendsto (admMomentumFlux (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) index) atTop (𝓝 momentum)) :
    Tendsto (admMomentumFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
      (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index) atTop (𝓝 momentum) := by
  have hzero := endChart.conformal_admMomentumFlux_sub_tendsto_zero data factor hsmooth hpositive hdecay
    factorRate hfactorRate hfactor index
  simpa only [sub_add_cancel, zero_add] using hzero.add hlimit

theorem conformal_admCharges_momentum_eq (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (transformed : ADMCharges (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
      (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive))) :
    transformed.momentum = original.momentum := by
  ext index
  exact tendsto_nhds_unique (transformed.momentum_limit index)
    (endChart.conformal_admMomentum_limit data factor hsmooth hpositive hdecay factorRate hfactorRate hfactor
      index (original.momentum index) (original.momentum_limit index))

end

end JSPPenrose.AsymptoticEnd
