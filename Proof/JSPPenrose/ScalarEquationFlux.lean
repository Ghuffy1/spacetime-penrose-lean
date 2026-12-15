module

public import JSPPenrose.RegularizedLaplacianSource

/-!
An integrable source on a coordinate tail supplies the flux limits of a
smooth scalar solution. The regularized conformal equation satisfies
this source condition under the established coefficient-decay estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_flux_limits_of_laplacian_equation (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (source : SpatialPoint → ℝ) (sourceRadius : ℝ) (hrend : endChart.radius ≤ sourceRadius)
    (hintegrable : IntegrableOn source {point : SpatialPoint | sourceRadius < ‖point‖})
    (hequation : ∀ point : SpatialPoint, sourceRadius < ‖point‖ →
      data.laplacian function (endChart.chart.symm point) = -source point) :
    ∃ value : ℝ, Tendsto (endChart.laplacianFlux data function) atTop (𝓝 value) ∧
      Tendsto (fun radius => coordinateSphereIntegral radius
        (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 value) := by
  obtain ⟨densityRadius, _, hdensity⟩ := endChart.exists_radius_volumeDensity_bounds data hdecay
  let radius := max sourceRadius densityRadius
  have hrsource : sourceRadius ≤ radius := le_max_left _ _
  have hrdensity : densityRadius ≤ radius := le_max_right _ _
  have hrend' : endChart.radius ≤ radius := hrend.trans hrsource
  have hset : MeasurableSet {point : SpatialPoint | radius < ‖point‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have htarget : {point : SpatialPoint | radius < ‖point‖} ⊆ endChart.chart.target := by
    intro point hpoint
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend'.trans_lt hpoint
  have hunweighted : IntegrableOn (fun point => data.laplacian function (endChart.chart.symm point))
      {point : SpatialPoint | radius < ‖point‖} := by
    apply (hintegrable.neg.mono_set (fun point hpoint => hrsource.trans_lt hpoint)).congr
    apply ae_restrict_of_forall_mem hset
    intro point hpoint
    exact (hequation point (hrsource.trans_lt hpoint)).symm
  have hcontinuous : Continuous (data.laplacian function) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian function) from
      fun point => data.laplacian_smoothAt (hsmooth.contMDiffAt (x := point))).continuous
  have hweightedContinuous : ContinuousOn (fun point => endChart.volumeDensity data point *
      data.laplacian function (endChart.chart.symm point)) {point : SpatialPoint | radius < ‖point‖} :=
    ((endChart.volumeDensity_continuousOn data).mul
      (hcontinuous.comp_continuousOn endChart.chart.symm.continuousOn)).mono htarget
  have hweighted : IntegrableOn (fun point => endChart.volumeDensity data point *
      data.laplacian function (endChart.chart.symm point)) {point : SpatialPoint | radius < ‖point‖} := by
    apply (hunweighted.norm.const_mul 2).mono' (hweightedContinuous.aestronglyMeasurable hset)
    apply ae_restrict_of_forall_mem hset
    intro point hpoint
    rw [norm_mul, Real.norm_of_nonneg (endChart.volumeDensity_nonneg data point)]
    exact mul_le_mul_of_nonneg_right (hdensity point (hrdensity.trans_lt hpoint)).2 (norm_nonneg _)
  obtain ⟨value, hvalue⟩ := endChart.exists_laplacianFlux_limit data function hsmooth
    (endChart.radius_pos.trans_le hrend') hrend' hweighted
  refine ⟨value, hvalue, ?_⟩
  have hdifference := endChart.laplacianRadialFlux_difference_tendsto_zero
    data function hsmooth hdecay hfunction
  simpa only [sub_zero, sub_sub_cancel] using hvalue.sub hdifference

theorem exists_flux_limits_of_regularized_equation (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function drift regularizer forcing : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (beta delta : ℝ) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hdriftDecay : DerivativeDecay 0 (1 + beta) (drift ∘ endChart.chart.symm))
    (hregularizerDecay : DerivativeDecay 0 2 (regularizer ∘ endChart.chart.symm))
    (hforcingDecay : DerivativeDecay 0 (3 + delta) (forcing ∘ endChart.chart.symm))
    (hequation : ∀ point ∈ endChart.chart.source,
      data.laplacian function point + data.regularizedLaplacianSource function drift regularizer forcing point = 0) :
    ∃ value : ℝ, Tendsto (endChart.laplacianFlux data function) atTop (𝓝 value) ∧
      Tendsto (fun radius => coordinateSphereIntegral radius
        (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 value) := by
  obtain ⟨radius, _, hrend, hintegrable⟩ := endChart.exists_radius_regularizedSource_integrable
    data function drift regularizer forcing hsmooth hdrift hregularizer hforcing hdecay hfunction
    beta delta hbeta hdelta hdriftDecay hregularizerDecay hforcingDecay
  apply endChart.exists_flux_limits_of_laplacian_equation data function hsmooth hdecay hfunction
    (data.regularizedLaplacianSource function drift regularizer forcing ∘ endChart.chart.symm)
    radius hrend hintegrable
  intro point hpoint
  have htarget : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  exact eq_neg_of_add_eq_zero_left (hequation _ (endChart.chart.map_target htarget))

theorem exists_conformalCharges_of_regularized_equation (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function drift regularizer forcing : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (hnonnegative : ∀ point, 0 ≤ function point)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 2 1 (function ∘ endChart.chart.symm))
    (beta delta : ℝ) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hdriftDecay : DerivativeDecay 0 (1 + beta) (drift ∘ endChart.chart.symm))
    (hregularizerDecay : DerivativeDecay 0 2 (regularizer ∘ endChart.chart.symm))
    (hforcingDecay : DerivativeDecay 0 (3 + delta) (forcing ∘ endChart.chart.symm))
    (hequation : ∀ point ∈ endChart.chart.source,
      data.laplacian function point + data.regularizedLaplacianSource function drift regularizer forcing point = 0)
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    ∃ radialFlux : ℝ,
      Tendsto (fun radius => coordinateSphereIntegral radius
        (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 radialFlux) ∧
      ∀ (parameter : ℝ) (hparameter : 0 ≤ parameter),
        ∃ transformed : ADMCharges
            (endChart.metricInCoordinates
              (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter))
            (endChart.tensorInCoordinates
              (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter)),
          transformed.energy = original.energy - parameter * radialFlux / (2 * Real.pi) ∧
            transformed.momentum = original.momentum := by
  obtain ⟨radialFlux, _, hflux⟩ := endChart.exists_flux_limits_of_regularized_equation data
    function drift regularizer forcing hsmooth hdrift hregularizer hforcing hdecay
    (hfunction.mono_order (by norm_num)) beta delta hbeta hdelta hdriftDecay hregularizerDecay hforcingDecay hequation
  refine ⟨radialFlux, hflux, ?_⟩
  intro parameter hparameter
  exact endChart.exists_conformalPerturbation_admCharges data function hsmooth hnonnegative
    parameter hparameter hdecay 1 (by norm_num) hfunction original radialFlux hflux

end

end JSPPenrose.AsymptoticEnd
