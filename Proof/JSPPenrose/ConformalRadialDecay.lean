module

public import JSPPenrose.ConformalEnergyDecay

/-!
The radial derivative of the fourth power has the same sphere-integral
limit as four times the radial derivative of the conformal factor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem radialDerivative_factor_continuousOn (endChart : AsymptoticEnd M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor) (power : ℕ) :
    ContinuousOn (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ power))
      endChart.chart.target := by
  intro point hpoint
  apply (radialDerivative_continuousAt
    ((endChart.scalarInCoordinates_contDiffAt factor hsmooth hpoint).pow power) _).continuousWithinAt
  have hnorm : 0 < ‖point‖ := endChart.radius_pos.trans (by simpa [endChart.chart_target] using hpoint)
  exact norm_pos_iff.mp hnorm

theorem exists_conformal_radialDerivative_difference_decay (endChart : AsymptoticEnd M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4) point -
          4 * radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate)) point‖ ≤
            constant * ‖point‖ ^ (-(2 * factorRate + 1)) := by
  have hfactorSmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 (fun coordinate => factor (endChart.chart.symm coordinate)) point := by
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

theorem conformal_radialDerivative_integral_difference_tendsto_zero (endChart : AsymptoticEnd M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (factorRate : ℝ) (hfactorRate : 1 / 2 < factorRate)
    (hfactor : DerivativeDecay 2 factorRate (fun point => factor (endChart.chart.symm point) - 1)) :
    Tendsto (fun radius =>
      coordinateSphereIntegral radius (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate) ^ 4)) -
        4 * coordinateSphereIntegral radius (radialDerivative (fun coordinate => factor (endChart.chart.symm coordinate))))
      atTop (𝓝 0) := by
  obtain ⟨constant, _, radius, hradius, hrend, hbound⟩ :=
    endChart.exists_conformal_radialDerivative_difference_decay factor hsmooth factorRate hfactorRate hfactor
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

end

end JSPPenrose.AsymptoticEnd
