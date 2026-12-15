module

public import JSPPenrose.ConformalPerturbationArea

/-!
An inequality proved for every positive member of the conformal family
passes to the original data. The inequalities for those members remain
explicit hypotheses of this limiting reduction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem penrose_of_conformalPerturbation_bounds (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (bound : ℝ) (hbound : 0 ≤ bound)
    (hupper : ∀ point, direction point ≤ bound)
    (hdecay : endChart.HasRequiredDecay data) (rate : ℝ) (hrate : 1 / 2 < rate)
    (hdirection : DerivativeDecay 2 rate (fun point => direction (endChart.chart.symm point)))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (radialFlux : ℝ)
    (hflux : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux))
    (hstrictBounds : ∀ (parameter : ℝ≥0), 0 < parameter →
      ∀ transformed : ADMCharges
          (endChart.metricInCoordinates
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property))
          (endChart.tensorInCoordinates
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property)),
        penroseAreaRadius
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property).minimumSmoothEnclosingArea ≤
          transformed.mass) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ original.mass := by
  have harea := data.conformalPerturbation_minimumArea_tendsto direction hsmooth hnonnegative
    bound hbound hupper
  have hradiusContinuous : Continuous (fun area : ℝ => penroseAreaRadius area) := by
    unfold penroseAreaRadius
    fun_prop
  have hradius := (hradiusContinuous.tendsto data.minimumSmoothEnclosingArea).comp harea
  have hmassContinuous : Continuous (fun parameter : ℝ≥0 =>
      invariantMass (original.energy - (parameter : ℝ) * radialFlux / (2 * Real.pi)) ‖original.momentum‖) := by
    unfold invariantMass
    fun_prop
  have hmass : Tendsto (fun parameter : ℝ≥0 =>
      invariantMass (original.energy - (parameter : ℝ) * radialFlux / (2 * Real.pi)) ‖original.momentum‖)
      (𝓝 0) (𝓝 original.mass) := by
    simpa only [NNReal.coe_zero, zero_mul, zero_div, sub_zero, ADMCharges.mass] using hmassContinuous.tendsto 0
  apply le_of_tendsto_of_tendsto
    (hradius.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0))
    (hmass.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with parameter hparameter
  obtain ⟨transformed, henergy, hmomentum⟩ :=
    endChart.exists_conformalPerturbation_admCharges data direction hsmooth hnonnegative
      parameter parameter.property hdecay rate hrate hdirection original radialFlux hflux
  simpa only [Function.comp_def, ADMCharges.mass, henergy, hmomentum] using
    hstrictBounds parameter hparameter transformed

variable [ConnectedSpace M]

theorem penrose_of_conformalPerturbation_bounds_of_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hcore : endChart.compactSet.Nonempty)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point)
    (hdecay : endChart.HasRequiredDecay data) (rate : ℝ) (hrate : 1 / 2 < rate)
    (hdirection : DerivativeDecay 2 rate (fun point => direction (endChart.chart.symm point)))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (radialFlux : ℝ)
    (hflux : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux))
    (hstrictBounds : ∀ (parameter : ℝ≥0), 0 < parameter →
      ∀ transformed : ADMCharges
          (endChart.metricInCoordinates
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property))
          (endChart.tensorInCoordinates
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property)),
        penroseAreaRadius
            (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property).minimumSmoothEnclosingArea ≤
          transformed.mass) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ original.mass := by
  obtain ⟨bound, hbound, hupper⟩ := endChart.exists_upperBound_of_directionDecay data hdecay hcore
    direction hsmooth (show 0 < rate by linarith) hdirection
  exact endChart.penrose_of_conformalPerturbation_bounds data direction hsmooth hnonnegative bound
    hbound.le hupper hdecay rate hrate hdirection original radialFlux hflux hstrictBounds

end

end JSPPenrose.AsymptoticEnd
