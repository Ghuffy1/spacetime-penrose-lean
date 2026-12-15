module

public import JSPPenrose.ConformalPerturbationCharges
public import JSPPenrose.ActualScalarNegativeFlux

/-!
The conformal ADM charge formulas require the factor and its first
derivative on the tail. This module proves those formulas under
first-order decay and applies them to the actual scalar with negative
radial flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_conformal_energyFlux_remainder_decay_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    ∃ exponent > (2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖energyFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) point -
            energyFluxIntegrand (endChart.metricInCoordinates data) point +
          2 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point‖ ≤
            constant * ‖point‖ ^ (-exponent) := by
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
    apply (endChart.scalarInCoordinates_contDiffAt factor hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
  obtain ⟨factorConstant, hfactorConstant, factorRadius, _, hfactorBound⟩ :=
    hfactor.pow_sub_one (by linarith) endChart.radius hfactorSmooth 4
  obtain ⟨originalRate, horiginalRate, hmetric, _⟩ := hdecay
  obtain ⟨metricConstant, hmetricConstant, metricRadius, _, hmetricBound⟩ := hmetric
  let radius := max endChart.radius (max factorRadius metricRadius)
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  have hrfactor : factorRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrmetric : metricRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨factorRate + originalRate + 1, by linarith, 36 * factorConstant * metricConstant,
    by positivity, radius, endChart.radius_pos.trans_le hrend, hrend, ?_⟩
  intro point hpoint
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hrend.trans_lt hpoint
  have hnorm : 0 < ‖point‖ := endChart.radius_pos.trans (hrend.trans_lt hpoint)
  have hfactorValue : ‖factor (endChart.chart.symm point) ^ 4 - 1‖ ≤
      factorConstant * ‖point‖ ^ (-factorRate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hfactorBound 0 (by norm_num) point (hrfactor.trans_lt hpoint)
  have hfactorDerivative : ‖fderiv ℝ (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point‖ ≤
      factorConstant * ‖point‖ ^ (-(factorRate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hfactorBound 1 (by norm_num) point (hrfactor.trans_lt hpoint)
  have hmetricValue : ‖endChart.metricInCoordinates data point - 1‖ ≤
      metricConstant * ‖point‖ ^ (-originalRate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hmetricBound 0 (by norm_num) point (hrmetric.trans_lt hpoint)
  have hmetricDerivative : ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ ≤
      metricConstant * ‖point‖ ^ (-(originalRate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hmetricBound 1 (by norm_num) point (hrmetric.trans_lt hpoint)
  have hbound := norm_energyFluxIntegrand_smul_remainder_le
    ((endChart.metricInCoordinates_contDiffAt data htarget).differentiableAt (by simp))
    (((hfactorSmooth point (hrend.trans_lt hpoint)).pow 4).differentiableAt (by norm_num)) hnorm
  change ‖energyFluxIntegrand (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4 •
      endChart.metricInCoordinates data coordinate) point -
        energyFluxIntegrand (endChart.metricInCoordinates data) point +
      2 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point‖ ≤ _
  apply hbound.trans
  calc
    _ ≤ 18 * ((factorConstant * ‖point‖ ^ (-factorRate)) *
          (metricConstant * ‖point‖ ^ (-(originalRate + 1))) +
        (factorConstant * ‖point‖ ^ (-(factorRate + 1))) *
          (metricConstant * ‖point‖ ^ (-originalRate))) := by
      gcongr
    _ = 18 * (factorConstant * metricConstant *
          (‖point‖ ^ (-factorRate) * ‖point‖ ^ (-(originalRate + 1))) +
        factorConstant * metricConstant *
          (‖point‖ ^ (-(factorRate + 1)) * ‖point‖ ^ (-originalRate))) := by ring
    _ = 36 * factorConstant * metricConstant * ‖point‖ ^ (-(factorRate + originalRate + 1)) := by
      rw [← Real.rpow_add hnorm, ← Real.rpow_add hnorm]
      have hfirst : -factorRate + -(originalRate + 1) = -(factorRate + originalRate + 1) := by ring
      have hsecond : -(factorRate + 1) + -originalRate = -(factorRate + originalRate + 1) := by ring
      rw [hfirst, hsecond]
      ring

theorem exists_conformal_radialDerivative_difference_decay_of_first_order_decay (endChart : AsymptoticEnd M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point -
          4 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)) point‖ ≤
            constant * ‖point‖ ^ (-(2 * factorRate + 1)) := by
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
    apply (endChart.scalarInCoordinates_contDiffAt factor hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
  obtain ⟨powerConstant, hpowerConstant, powerRadius, _, hpowerBound⟩ :=
    hfactor.pow_sub_one (by linarith) endChart.radius hfactorSmooth 3
  obtain ⟨factorConstant, hfactorConstant, factorRadius, _, hfactorBound⟩ := hfactor
  let radius := max endChart.radius (max powerRadius factorRadius)
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  have hrpower : powerRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrfactor : factorRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨12 * powerConstant * factorConstant, by positivity, radius,
    endChart.radius_pos.trans_le hrend, hrend, ?_⟩
  intro point hpoint
  have hnorm : 0 < ‖point‖ := endChart.radius_pos.trans (hrend.trans_lt hpoint)
  have hpowerValue : ‖factor (endChart.chart.symm point) ^ 3 - 1‖ ≤
      powerConstant * ‖point‖ ^ (-factorRate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hpowerBound 0 (by norm_num) point (hrpower.trans_lt hpoint)
  have hfactorDerivative : ‖fderiv ℝ (fun coordinate => factor (endChart.chart.symm coordinate)) point‖ ≤
      factorConstant * ‖point‖ ^ (-(factorRate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hfactorBound 1 (by norm_num) point (hrfactor.trans_lt hpoint)
  have hdifference :
      radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point -
        4 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)) point =
      4 * (factor (endChart.chart.symm point) ^ 3 - 1) *
        radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
    rw [radialDerivative_pow ((hfactorSmooth point (hrend.trans_lt hpoint)).differentiableAt (by norm_num))]
    norm_num
    ring
  rw [hdifference, norm_mul, norm_mul, Real.norm_ofNat]
  calc
    _ ≤ 4 * (powerConstant * ‖point‖ ^ (-factorRate)) *
        (3 * (factorConstant * ‖point‖ ^ (-(factorRate + 1)))) := by
      gcongr
      exact (norm_radialDerivative_le _ point hnorm).trans
        (mul_le_mul_of_nonneg_left hfactorDerivative (by norm_num))
    _ = (12 * powerConstant * factorConstant) *
        (‖point‖ ^ (-factorRate) * ‖point‖ ^ (-(factorRate + 1))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hnorm]
      congr 2
      ring

theorem conformal_radialDerivative_integral_difference_tendsto_zero_of_first_order_decay (endChart : AsymptoticEnd M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun radius =>
      coordinateSphereIntegral radius (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4)) -
        4 * coordinateSphereIntegral radius (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate))))
      atTop (𝓝 0) := by
  obtain ⟨constant, _, radius, hradius, hrend, hbound⟩ :=
    endChart.exists_conformal_radialDerivative_difference_decay_of_first_order_decay factor hsmooth factorRate hfactorRate hfactor
  have hraw := coordinateSphereIntegral_tendsto_zero_of_power_decay
    (fun point => radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point -
      4 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)) point)
    (2 * factorRate + 1) constant radius (by linarith) hradius hbound
  have hfourContinuous : ContinuousOn
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target] using endChart.radialDerivative_factor_continuousOn factor hsmooth 4
  have honeContinuous : ContinuousOn
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    simpa only [endChart.chart_target, pow_one] using endChart.radialDerivative_factor_continuousOn factor hsmooth 1
  apply hraw.congr'
  filter_upwards [eventually_gt_atTop radius] with r hr
  have hrpositive : 0 < r := hradius.trans hr
  have hfour := integrable_on_coordinateSphere hfourContinuous hrpositive (hrend.trans_lt hr)
  have hone := integrable_on_coordinateSphere honeContinuous hrpositive (hrend.trans_lt hr)
  unfold coordinateSphereIntegral
  rw [integral_sub hfour (hone.const_mul 4), integral_const_mul]
  ring

theorem conformal_admEnergyFlux_fourthPower_tendsto_zero_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun radius =>
      admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) radius -
        admEnergyFlux (endChart.metricInCoordinates data) radius +
      coordinateSphereIntegral radius
        (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4)) / (8 * Real.pi))
      atTop (𝓝 0) := by
  obtain ⟨exponent, hexponent, constant, _, radius, hradius, hrend, hbound⟩ :=
    endChart.exists_conformal_energyFlux_remainder_decay_of_first_order_decay data factor hsmooth hpositive hdecay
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

theorem conformal_admEnergyFlux_corrected_tendsto_zero_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun radius =>
      admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) radius -
        admEnergyFlux (endChart.metricInCoordinates data) radius +
      coordinateSphereIntegral radius
        (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate))) / (2 * Real.pi))
      atTop (𝓝 0) := by
  have hfour := endChart.conformal_admEnergyFlux_fourthPower_tendsto_zero_of_first_order_decay data factor hsmooth hpositive
    hdecay factorRate hfactorRate hfactor
  have hradial := endChart.conformal_radialDerivative_integral_difference_tendsto_zero_of_first_order_decay factor hsmooth
    factorRate hfactorRate hfactor
  have h := hfour.sub (hradial.div_const (8 * Real.pi))
  simp only [zero_div, sub_zero] at h
  convert h using 1
  funext radius
  ring

theorem conformal_admEnergy_limit_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (energy radialFlux : ℝ)
    (henergy : Tendsto (admEnergyFlux (endChart.metricInCoordinates data)) atTop (𝓝 energy))
    (hradial : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)))) atTop (𝓝 radialFlux)) :
    Tendsto (admEnergyFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)))
      atTop (𝓝 (energy - radialFlux / (2 * Real.pi))) := by
  have hzero := endChart.conformal_admEnergyFlux_corrected_tendsto_zero_of_first_order_decay data factor hsmooth hpositive
    hdecay factorRate hfactorRate hfactor
  have h := (hzero.add henergy).sub (hradial.div_const (2 * Real.pi))
  simp only [zero_add] at h
  convert h using 1
  funext radius
  ring

theorem exists_conformal_momentumFlux_difference_decay_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    ∃ exponent > (2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ → ∀ index : SpatialIndex,
        ‖momentumFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
            (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index point -
          momentumFluxIntegrand (endChart.metricInCoordinates data)
            (endChart.tensorInCoordinates data) index point‖ ≤ constant * ‖point‖ ^ (-exponent) := by
  obtain ⟨metricRadius, _, hmetric⟩ := endChart.exists_radius_metric_norm_bound data hdecay
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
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

theorem conformal_admMomentumFlux_sub_tendsto_zero_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (index : SpatialIndex) :
    Tendsto (fun radius =>
      admMomentumFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
          (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index radius -
        admMomentumFlux (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index radius)
      atTop (𝓝 0) := by
  obtain ⟨exponent, hexponent, constant, _, radius, hradius, hrend, hbound⟩ :=
    endChart.exists_conformal_momentumFlux_difference_decay_of_first_order_decay data factor hsmooth hpositive hdecay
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

theorem conformal_admMomentum_limit_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1))
    (index : SpatialIndex) (momentum : ℝ)
    (hlimit : Tendsto (admMomentumFlux (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) index) atTop (𝓝 momentum)) :
    Tendsto (admMomentumFlux (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
      (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index) atTop (𝓝 momentum) := by
  have hzero := endChart.conformal_admMomentumFlux_sub_tendsto_zero_of_first_order_decay data factor hsmooth hpositive hdecay
    factorRate hfactorRate hfactor index
  simpa only [sub_add_cancel, zero_add] using hzero.add hlimit

theorem exists_conformal_admCharges_of_first_order_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 1 factorRate (fun point => factor (endChart.chart.symm point) - 1))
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
    energy_limit := endChart.conformal_admEnergy_limit_of_first_order_decay data factor hsmooth hpositive hdecay
      factorRate hfactorRate hfactor original.energy radialFlux original.energy_limit hradial
    momentum_limit := fun index => endChart.conformal_admMomentum_limit_of_first_order_decay data factor hsmooth hpositive
      hdecay factorRate hfactorRate hfactor index (original.momentum index) (original.momentum_limit index)
  }, rfl, rfl⟩

theorem conformalPerturbation_factorDecay_of_first_order_decay (endChart : AsymptoticEnd M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction) (parameter rate : ℝ)
    (hdecay : DerivativeDecay 1 rate (fun point => direction (endChart.chart.symm point))) :
    DerivativeDecay 1 rate
      (fun point => (1 + parameter * direction (endChart.chart.symm point)) - 1) := by
  have hregular (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 (fun x => direction (endChart.chart.symm x)) point := by
    apply (endChart.scalarInCoordinates_contDiffAt direction hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
  simpa only [add_sub_cancel_left, smul_eq_mul] using hdecay.const_smul parameter endChart.radius hregular

theorem exists_conformalPerturbation_admCharges_of_first_order_decay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (hdecay : endChart.HasRequiredDecay data) (rate : ℝ) (hrate : 1 / 2 < rate)
    (hdirection : DerivativeDecay 1 rate (fun point => direction (endChart.chart.symm point)))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (radialFlux : ℝ)
    (hflux : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux)) :
    ∃ transformed : ADMCharges
        (endChart.metricInCoordinates (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter))
        (endChart.tensorInCoordinates (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter)),
      transformed.energy = original.energy - parameter * radialFlux / (2 * Real.pi) ∧
        transformed.momentum = original.momentum :=
  endChart.exists_conformal_admCharges_of_first_order_decay data (fun point => 1 + parameter * direction point)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) hdecay rate hrate
    (endChart.conformalPerturbation_factorDecay_of_first_order_decay direction hsmooth parameter rate hdirection)
    original (parameter * radialFlux)
    (endChart.conformalPerturbation_radialFlux_limit direction hsmooth parameter radialFlux hflux)

theorem exists_scalar_with_positive_conformal_energy_shift [T2Space M] [ConnectedSpace M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) :
    ∃ coefficients : ScalarEquationCoefficients endChart data,
      ∃ function : M → ℝ, ∃ hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function,
        ∃ hnonnegative : ∀ point, 0 ≤ function point,
          (∀ point, 0 < function point) ∧
          (∀ point : BoundaryPoint M,
            mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) ∧
          Tendsto function (cocompact M) (𝓝 0) ∧
          LocalScalarWeakEquations data function coefficients.drift
            coefficients.regularizer coefficients.forcing ∧
          (∀ point, data.laplacian function point + data.regularizedLaplacianSource function
            coefficients.drift coefficients.regularizer coefficients.forcing point = 0) ∧
          DerivativeDecay 1 1 (function ∘ endChart.chart.symm) ∧
          ∃ radialFlux < (0 : ℝ),
            Tendsto (endChart.laplacianFlux data function) atTop (𝓝 radialFlux) ∧
            Tendsto (fun radius => coordinateSphereIntegral radius
              (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 radialFlux) ∧
            ∃ slope > (0 : ℝ), slope = -radialFlux / (2 * Real.pi) ∧
              ∀ (parameter : ℝ) (hparameter : 0 ≤ parameter),
                ∃ transformed : ADMCharges
                    (endChart.metricInCoordinates
                      (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter))
                    (endChart.tensorInCoordinates
                      (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter)),
                  transformed.energy = original.energy + parameter * slope ∧
                    transformed.momentum = original.momentum := by
  obtain ⟨coefficients, function, hsmooth, hpositive, hneumann, hlimit,
    hweak, hequation, hfirst, radialFlux, hnegative, hweighted, hradial⟩ :=
      endChart.exists_positive_smooth_scalar_with_negative_flux data hdecay hcore
  have hnonnegative : ∀ point, 0 ≤ function point := fun point => (hpositive point).le
  let slope := -radialFlux / (2 * Real.pi)
  have hslope : 0 < slope := div_pos (neg_pos.mpr hnegative) (by positivity)
  refine ⟨coefficients, function, hsmooth, hnonnegative, hpositive, hneumann,
    hlimit, hweak, hequation, hfirst, radialFlux, hnegative, hweighted, hradial,
    slope, hslope, rfl, ?_⟩
  intro parameter hparameter
  obtain ⟨transformed, henergy, hmomentum⟩ :=
    endChart.exists_conformalPerturbation_admCharges_of_first_order_decay data function hsmooth
      hnonnegative parameter hparameter hdecay 1 (by norm_num) hfirst original radialFlux hradial
  refine ⟨transformed, ?_, hmomentum⟩
  rw [henergy]
  dsimp only [slope]
  ring

end

end JSPPenrose.AsymptoticEnd
