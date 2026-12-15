module

public import JSPPenrose.LocalLevelCurve
public import JSPPenrose.CoordinateFrame
public import JSPPenrose.MetricGradient

/-!
Transfer of the exact moving-level curve to a smooth manifold chart.
The chosen transverse direction is the coordinate image of the actual
unit gradient, so its velocity is purely normal at the base point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_normal_moving_level_curve (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    {point : M} (hpoint : point ∈ chart.chart.source)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ∃ curve : ℝ → M, curve 0 = point ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ curve 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((perturbation point / data.tangentNorm point (data.gradient function point)) •
            data.unitGradient function point)) ∧
      ∀ᶠ parameter in 𝓝 (0 : ℝ), curve parameter ∈ chart.chart.source ∧
        function (curve parameter) - parameter * perturbation (curve parameter) = function point := by
  let coordinate := chart.chart point
  let normal := data.unitGradient function point
  let direction := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart point normal
  let coordinateFunction := function ∘ chart.chart.symm
  let coordinatePerturbation := perturbation ∘ chart.chart.symm
  have hcoordinate : coordinate ∈ chart.chart.target := chart.chart.map_source hpoint
  have hback : chart.chart.symm coordinate = point := chart.chart.left_inv hpoint
  have hfunctionCoordinates : ContDiffOn ℝ ∞ coordinateFunction chart.chart.target := by
    intro other hother
    exact ((hfunction (chart.chart.symm other)).comp other
      (chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hother))).contDiffAt.contDiffWithinAt
  have hperturbationCoordinates : ContDiffOn ℝ ∞ coordinatePerturbation chart.chart.target := by
    intro other hother
    exact ((hperturbation (chart.chart.symm other)).comp other
      (chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hother))).contDiffAt.contDiffWithinAt
  have hinverseDirection : chart.inverseDifferential coordinate direction = normal := by
    have h := congrArg (fun derivative => derivative normal)
      (chart.chart_differentiable.symm_comp_deriv hpoint)
    change mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.chart.symm coordinate direction = normal at h
    exact h
  have hderivative : fderiv ℝ coordinateFunction coordinate direction =
      data.tangentNorm point (data.gradient function point) := by
    have hchain := mvfderiv_comp_apply coordinate
      (show MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm coordinate) by
        rw [hback]; exact hfunction.mdifferentiableAt (by simp))
      (chart.chart_differentiable.mdifferentiableAt_symm hcoordinate) direction
    rw [mvfderiv_eq_fderiv] at hchain
    have hchainCoordinate : fderiv ℝ coordinateFunction coordinate direction =
        mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm coordinate)
          (chart.inverseDifferential coordinate direction) := by
      simpa +instances only [coordinateFunction, inverseDifferential,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        NormedSpace.fromTangentSpace, tangentSpaceCastModel] using! hchain
    rw [hinverseDirection, hback] at hchainCoordinate
    exact hchainCoordinate.trans (data.unitGradient_derivative hregular)
  have hnonzero : fderiv ℝ coordinateFunction coordinate direction ≠ 0 := by
    rw [hderivative]
    exact (data.gradient_norm_pos hregular).ne'
  obtain ⟨coordinateCurve, hcurveZero, hcurveSmooth, hcurveDerivative, hcurveLevel⟩ :=
    exists_smooth_moving_level_curve coordinateFunction coordinatePerturbation
      chart.chart.target chart.chart.open_target hfunctionCoordinates hperturbationCoordinates
      coordinate direction hcoordinate hnonzero
  let curve : ℝ → M := chart.chart.symm ∘ coordinateCurve
  have hcurveZeroManifold : curve 0 = point := by
    change chart.chart.symm (coordinateCurve 0) = point
    rw [hcurveZero, hback]
  have hcurveSmoothManifold : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ curve 0 := by
    exact (chart.inverse_smooth.contMDiffAt
      (chart.chart.open_target.mem_nhds (show coordinateCurve 0 ∈ chart.chart.target from hcurveZero.symm ▸ hcoordinate))).comp
      0 hcurveSmooth.contMDiffAt
  have hinverseSmooth : MDifferentiableAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3)
      chart.chart.symm (coordinateCurve 0) := by
    rw [hcurveZero]
    exact chart.chart_differentiable.mdifferentiableAt_symm hcoordinate
  have hcurveDerivativeManifold := hinverseSmooth.hasMFDerivAt.comp 0
    hcurveDerivative.hasFDerivAt.hasMFDerivAt
  refine ⟨curve, hcurveZeroManifold, hcurveSmoothManifold, ?_, ?_⟩
  · apply hcurveDerivativeManifold.congr_mfderiv
    rw [hcurveZero]
    have hvalue : coordinatePerturbation coordinate = perturbation point := by
      change perturbation (chart.chart.symm coordinate) = perturbation point
      rw [hback]
    have hlinear : (chart.inverseDifferential coordinate).comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((coordinatePerturbation coordinate /
            fderiv ℝ coordinateFunction coordinate direction) • direction)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          ((perturbation point / data.tangentNorm point (data.gradient function point)) • normal) := by
      rw [ContinuousLinearMap.comp_toSpanSingleton, map_smul,
        hinverseDirection, hderivative, hvalue,
        ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    simpa +instances only [hcurveZero, inverseDifferential,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton, normal] using! hlinear
  · filter_upwards [hcurveLevel] with parameter hparameter
    refine ⟨chart.chart.map_target hparameter.1, ?_⟩
    change coordinateFunction (coordinateCurve parameter) -
      parameter * coordinatePerturbation (coordinateCurve parameter) = function point
    rw [hparameter.2]
    change function (chart.chart.symm coordinate) = function point
    rw [hback]

end

end JSPPenrose.SmoothCoordinateChart
