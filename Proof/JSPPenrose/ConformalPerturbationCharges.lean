module

public import JSPPenrose.ConformalPerturbationBoundary

/-!
The affine conformal family retains the required decay and has an exact
linear ADM energy shift, determined by the direction's radial flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem radialDerivative_affine {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hdiff : DifferentiableAt ℝ function point) (constant scalar : ℝ) :
    radialDerivative (fun x => constant + scalar * function x) point =
      scalar * radialDerivative function point := by
  have hpartial (index : SpatialIndex) :
      partialDerivative index (fun x => constant + scalar * function x) point =
        scalar * partialDerivative index function point := by
    unfold partialDerivative
    rw [fderiv_const_add, fderiv_const_mul hdiff scalar]
    simp only [smul_apply, smul_eq_mul]
  unfold radialDerivative
  simp_rw [hpartial, mul_assoc]
  rw [Finset.mul_sum]

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformalPerturbation_factorDecay (endChart : AsymptoticEnd M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction) (parameter rate : ℝ)
    (hdecay : DerivativeDecay 2 rate (fun point => direction (endChart.chart.symm point))) :
    DerivativeDecay 2 rate
      (fun point => (1 + parameter * direction (endChart.chart.symm point)) - 1) := by
  have hregular (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 (fun x => direction (endChart.chart.symm x)) point := by
    apply (endChart.scalarInCoordinates_contDiffAt direction hsmooth _).of_le (by simp)
    simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
  simpa only [add_sub_cancel_left, smul_eq_mul] using hdecay.const_smul parameter endChart.radius hregular

theorem hasRequiredDecay_conformalPerturbation (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (hdecay : endChart.HasRequiredDecay data) (rate : ℝ) (hrate : 1 / 2 < rate)
    (hdirection : DerivativeDecay 2 rate (fun point => direction (endChart.chart.symm point))) :
    endChart.HasRequiredDecay (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter) :=
  endChart.hasRequiredDecay_conformal data (fun point => 1 + parameter * direction point)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) hdecay rate hrate
    (endChart.conformalPerturbation_factorDecay direction hsmooth parameter rate hdirection)

theorem conformalPerturbation_radialFlux_limit (endChart : AsymptoticEnd M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction) (parameter radialFlux : ℝ)
    (hflux : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux)) :
    Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => 1 + parameter * direction (endChart.chart.symm point))))
      atTop (𝓝 (parameter * radialFlux)) := by
  apply (hflux.const_mul parameter).congr'
  filter_upwards [eventually_gt_atTop endChart.radius] with radius hradius
  have hrpositive : 0 < radius := endChart.radius_pos.trans hradius
  have hpartial (unit : SpatialUnitSphere) :
      radialDerivative (fun point => 1 + parameter * direction (endChart.chart.symm point))
          (radius • (unit : SpatialPoint)) =
        parameter * radialDerivative (fun point => direction (endChart.chart.symm point))
          (radius • (unit : SpatialPoint)) := by
    apply radialDerivative_affine
    apply (endChart.scalarInCoordinates_contDiffAt direction hsmooth _).differentiableAt (by simp)
    rw [endChart.chart_target]
    have hnorm : ‖radius • (unit : SpatialPoint)‖ = radius := by
      rw [norm_smul, Real.norm_of_nonneg hrpositive.le]
      simp
    simpa only [mem_ofPred_eq, hnorm] using hradius
  unfold coordinateSphereIntegral
  have hintegral :
      (∫ unit : SpatialUnitSphere, radialDerivative
        (fun point => 1 + parameter * direction (endChart.chart.symm point))
          (radius • (unit : SpatialPoint)) ∂unitSphereArea) =
      parameter * ∫ unit : SpatialUnitSphere, radialDerivative
        (fun point => direction (endChart.chart.symm point))
          (radius • (unit : SpatialPoint)) ∂unitSphereArea := by
    simp_rw [hpartial]
    exact integral_const_mul parameter _
  rw [hintegral]
  ring

theorem exists_conformalPerturbation_admCharges (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (hdecay : endChart.HasRequiredDecay data) (rate : ℝ) (hrate : 1 / 2 < rate)
    (hdirection : DerivativeDecay 2 rate (fun point => direction (endChart.chart.symm point)))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (radialFlux : ℝ)
    (hflux : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux)) :
    ∃ transformed : ADMCharges
        (endChart.metricInCoordinates (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter))
        (endChart.tensorInCoordinates (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter)),
      transformed.energy = original.energy - parameter * radialFlux / (2 * Real.pi) ∧
        transformed.momentum = original.momentum :=
  endChart.exists_conformal_admCharges data (fun point => 1 + parameter * direction point)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) hdecay rate hrate
    (endChart.conformalPerturbation_factorDecay direction hsmooth parameter rate hdirection)
    original (parameter * radialFlux)
    (endChart.conformalPerturbation_radialFlux_limit direction hsmooth parameter radialFlux hflux)

theorem conformalPerturbation_admEnergy_eq (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (hdecay : endChart.HasRequiredDecay data) (rate : ℝ) (hrate : 1 / 2 < rate)
    (hdirection : DerivativeDecay 2 rate (fun point => direction (endChart.chart.symm point)))
    (original : ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data))
    (transformed : ADMCharges
      (endChart.metricInCoordinates (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter))
      (endChart.tensorInCoordinates (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter)))
    (radialFlux : ℝ)
    (hflux : Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (fun point => direction (endChart.chart.symm point)))) atTop (𝓝 radialFlux)) :
    transformed.energy = original.energy + parameter * (-radialFlux / (2 * Real.pi)) := by
  have h := endChart.conformal_admCharges_energy_eq data (fun point => 1 + parameter * direction point)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) hdecay rate hrate
    (endChart.conformalPerturbation_factorDecay direction hsmooth parameter rate hdirection)
    original transformed (parameter * radialFlux)
    (endChart.conformalPerturbation_radialFlux_limit direction hsmooth parameter radialFlux hflux)
  rw [h]
  ring

end AsymptoticEnd

end

end JSPPenrose
