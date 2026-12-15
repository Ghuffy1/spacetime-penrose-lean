module

public import JSPPenrose.ConformalRadialDecay

/-!
The conformal ADM energy changes by the limit of the radial flux of the
factor. No existence or sign of that radial limit is assumed implicitly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_admEnergyFlux_fourthPower_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun radius =>
      admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) radius -
        admEnergyFlux (endChart.metricInCoordinates data) radius +
      coordinateSphereIntegral radius
        (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4)) / (8 * Real.pi))
      atTop (𝓝 0) := by
  obtain ⟨exponent, hexponent, constant, _, radius, hradius, hrend, hbound⟩ :=
    endChart.exists_conformal_energyFlux_remainder_decay data factor hsmooth hpositive hdecay
      factorRate hfactorRate hfactor
  let remainder := fun point =>
    energyFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) point -
      energyFluxIntegrand (endChart.metricInCoordinates data) point +
        2 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point
  have hraw := coordinateSphereIntegral_tendsto_zero_of_power_decay remainder exponent constant radius
    hexponent hradius hbound
  have hnewContinuous : ContinuousOn
      (energyFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target] using
      endChart.energyFluxIntegrand_continuousOn (data.conformal factor hsmooth hpositive)
  have holdContinuous : ContinuousOn (energyFluxIntegrand (endChart.metricInCoordinates data))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target] using endChart.energyFluxIntegrand_continuousOn data
  have hradialContinuous : ContinuousOn
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target] using endChart.radialDerivative_factor_continuousOn factor hsmooth 4
  have hequal : (fun radius =>
      admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) radius -
        admEnergyFlux (endChart.metricInCoordinates data) radius +
      coordinateSphereIntegral radius
        (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4)) / (8 * Real.pi)) =ᶠ[atTop]
      (fun radius => coordinateSphereIntegral radius remainder / (16 * Real.pi)) := by
    filter_upwards [eventually_gt_atTop radius] with r hr
    have hrpositive : 0 < r := hradius.trans hr
    have hnew := integrable_on_coordinateSphere hnewContinuous hrpositive (hrend.trans_lt hr)
    have hold := integrable_on_coordinateSphere holdContinuous hrpositive (hrend.trans_lt hr)
    have hradial := integrable_on_coordinateSphere hradialContinuous hrpositive (hrend.trans_lt hr)
    have hsub : Integrable (fun direction : SpatialUnitSphere =>
        energyFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
            (r • (direction : SpatialPoint)) -
          energyFluxIntegrand (endChart.metricInCoordinates data) (r • (direction : SpatialPoint)))
        unitSphereArea := hnew.sub hold
    unfold admEnergyFlux coordinateSphereIntegral remainder
    rw [integral_add hsub (hradial.const_mul 2), integral_sub hnew hold,
      integral_const_mul]
    ring
  simpa only [zero_div] using (hraw.div_const (16 * Real.pi)).congr' hequal.symm

theorem conformal_admEnergyFlux_corrected_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun radius =>
      admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) radius -
        admEnergyFlux (endChart.metricInCoordinates data) radius +
      coordinateSphereIntegral radius
        (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate))) / (2 * Real.pi))
      atTop (𝓝 0) := by
  have hfour := endChart.conformal_admEnergyFlux_fourthPower_tendsto_zero data factor hsmooth hpositive
    hdecay factorRate hfactorRate hfactor
  have hradial := endChart.conformal_radialDerivative_integral_difference_tendsto_zero factor hsmooth
    factorRate hfactorRate hfactor
  have h := hfour.sub (hradial.div_const (8 * Real.pi))
  simp only [zero_div, sub_zero] at h
  convert h using 1
  funext radius
  ring

theorem conformal_admEnergy_limit (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (energy radialFlux : ℝ)
    (henergy : Tendsto (admEnergyFlux (endChart.metricInCoordinates data)) atTop (𝓝 energy))
    (hradial : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)))) atTop (𝓝 radialFlux)) :
    Tendsto (admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)))
      atTop (𝓝 (energy - radialFlux / (2 * Real.pi))) := by
  have hzero := endChart.conformal_admEnergyFlux_corrected_tendsto_zero data factor hsmooth hpositive
    hdecay factorRate hfactorRate hfactor
  have h := (hzero.add henergy).sub (hradial.div_const (2 * Real.pi))
  simp only [zero_add] at h
  convert h using 1
  funext radius
  ring

theorem conformal_admCharges_energy_eq (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (transformed : ADMCharges (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
      (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)))
    (radialFlux : ℝ)
    (hradial : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)))) atTop (𝓝 radialFlux)) :
    transformed.energy = original.energy - radialFlux / (2 * Real.pi) :=
  tendsto_nhds_unique transformed.energy_limit
    (endChart.conformal_admEnergy_limit data factor hsmooth hpositive hdecay factorRate hfactorRate hfactor
      original.energy radialFlux original.energy_limit hradial)

theorem conformal_radialFlux_limit_of_admCharges (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (transformed : ADMCharges (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
      (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive))) :
    Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate))))
      atTop (𝓝 (2 * Real.pi * (original.energy - transformed.energy))) := by
  have hzero := endChart.conformal_admEnergyFlux_corrected_tendsto_zero data factor hsmooth hpositive
    hdecay factorRate hfactorRate hfactor
  have h := (hzero.sub (transformed.energy_limit.sub original.energy_limit)).const_mul (2 * Real.pi)
  convert h using 1
  · funext radius
    field_simp [Real.pi_ne_zero]
    ring
  · congr 1
    ring

theorem exists_conformal_admCharges (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (radialFlux : ℝ)
    (hradial : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)))) atTop (𝓝 radialFlux)) :
    ∃ transformed : ADMCharges (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
        (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)),
      transformed.energy = original.energy - radialFlux / (2 * Real.pi) ∧
        transformed.momentum = original.momentum := by
  refine ⟨{
    energy := original.energy - radialFlux / (2 * Real.pi)
    momentum := original.momentum
    energy_limit := endChart.conformal_admEnergy_limit data factor hsmooth hpositive hdecay
      factorRate hfactorRate hfactor original.energy radialFlux original.energy_limit hradial
    momentum_limit := fun index => endChart.conformal_admMomentum_limit data factor hsmooth hpositive
      hdecay factorRate hfactorRate hfactor index (original.momentum index) (original.momentum_limit index)
  }, rfl, rfl⟩

end

end JSPPenrose.AsymptoticEnd
