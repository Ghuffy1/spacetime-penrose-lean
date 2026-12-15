module

public import JSPPenrose.ConformalEnergyFlux

/-!
The conformal energy-flux remainder has decay exponent greater than two.
The estimate retains the original metric and the actual conformal factor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_conformal_energyFlux_remainder_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (hpositive : ∀ point, 0 < factor point)
    (hdecay : endChart.HasRequiredDecay data) (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    ∃ exponent > (2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖energyFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive)) point -
            energyFluxIntegrand (endChart.metricInCoordinates data) point +
          2 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point‖ ≤
            constant * ‖point‖ ^ (-exponent) := by
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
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

end

end JSPPenrose.AsymptoticEnd
