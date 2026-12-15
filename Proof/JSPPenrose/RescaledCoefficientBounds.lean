module

public import JSPPenrose.ScaledDecayBounds
public import JSPPenrose.ConnectionDerivativeBounds
public import JSPPenrose.DifferentiatedScalarCoefficients

/-!
Uniform first derivative bounds and arbitrary closeness to the identity
for the actual principal coefficients on affinely rescaled tail balls.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix.Norms.Elementwise

theorem eventually_small_on_rescaled_ball {F : Type*} [NormedAddCommGroup F]
    {function : SpatialPoint → F} (hlimit : Tendsto function (cocompact SpatialPoint) (𝓝 0))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ radius ≥ (1 : ℝ), ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
      ∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖function (center + scale • point)‖ < epsilon := by
  have hsmall : ∀ᶠ point in cocompact SpatialPoint, ‖function point‖ < epsilon :=
    hlimit.norm.eventually_lt_const (by simpa only [norm_zero] using hepsilon)
  obtain ⟨compactSet, hcompact, hcompactBound⟩ := mem_cocompact.mp hsmall
  obtain ⟨oldRadius, _holdRadius, hnormBound⟩ := hcompact.isBounded.exists_pos_norm_le
  refine ⟨max 1 oldRadius, le_max_left _ _, ?_⟩
  intro scale hscale center hcenter point hpoint
  have hscalePositive : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hscale.le)
  have hpointLower := (norm_affine_rescale_bounds center point scale hscalePositive.le hcenter hpoint).1
  apply hcompactBound
  intro hmem
  have hnorm := hnormBound (center + scale • point) hmem
  have hlarge := (le_max_right 1 oldRadius).trans_lt hscale
  linarith

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_coordinatePrincipal_derivative_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), DerivativeDecay 1 rate
      (fun point => coordinatePrincipal (endChart.metricInCoordinates data) point - 1) := by
  obtain ⟨rate, hrate, constant, hconstant, radius, hradius, hend, _helliptic, hbound⟩ :=
    endChart.exists_tail_metric_derivative_bounds data hdecay
  let matrixMap := RegularizedNorm.matrixOperatorMap
  let bound := (1 + ‖matrixMap‖) * constant
  have hboundPositive : 0 < bound := by dsimp only [bound]; positivity
  have hboundLe : ‖matrixMap‖ * constant ≤ bound := by
    dsimp only [bound]
    nlinarith [norm_nonneg matrixMap]
  refine ⟨rate, hrate, bound, hboundPositive, radius, hradius, ?_⟩
  intro order horder point hpoint
  obtain ⟨_hprincipal, hinverseValue, _hfirst, _hsecond, hinverseFirst, _hconnection⟩ := hbound point hpoint
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hend.trans_lt hpoint
  have hinverse := contDiffAt_tensor_inverse (endChart.metricInCoordinates_contDiffAt data htarget)
    (endChart.metricInCoordinates_posDef data htarget).det_pos.ne'
  interval_cases order
  · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero]
    have hmap : coordinatePrincipal (endChart.metricInCoordinates data) point - 1 =
        matrixMap ((endChart.metricInCoordinates data point)⁻¹ - 1) := by
      change Elliptic.matrixCLM ((endChart.metricInCoordinates data point)⁻¹) - 1 =
        Elliptic.matrixCLM ((endChart.metricInCoordinates data point)⁻¹ - 1)
      simp only [Elliptic.matrixCLM, map_sub, map_one]
    rw [hmap]
    calc
      _ ≤ ‖matrixMap‖ * ‖(endChart.metricInCoordinates data point)⁻¹ - 1‖ := matrixMap.le_opNorm _
      _ ≤ ‖matrixMap‖ * (constant * ‖point‖ ^ (-rate)) := by gcongr
      _ = (‖matrixMap‖ * constant) * ‖point‖ ^ (-rate) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hboundLe (Real.rpow_nonneg (norm_nonneg point) _)
  · simp only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one]
    have hmap : coordinatePrincipal (endChart.metricInCoordinates data) =
        matrixMap ∘ (fun other => (endChart.metricInCoordinates data other)⁻¹) := rfl
    rw [hmap, fderiv_comp point matrixMap.differentiableAt (hinverse.differentiableAt (by simp)), matrixMap.fderiv]
    calc
      _ ≤ ‖matrixMap‖ * ‖fderiv ℝ (fun other => (endChart.metricInCoordinates data other)⁻¹) point‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖matrixMap‖ * (constant * ‖point‖ ^ (-(rate + 1))) := by gcongr
      _ = (‖matrixMap‖ * constant) * ‖point‖ ^ (-(rate + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hboundLe (Real.rpow_nonneg (norm_nonneg point) _)

theorem exists_uniform_rescaled_principal_bounds (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ bound > (0 : ℝ), ∃ radius ≥ (1 : ℝ), endChart.radius ≤ radius ∧
      ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
      Elliptic.IsUniformlyElliptic
        (fun point => coordinatePrincipal (endChart.metricInCoordinates data) (center + scale • point))
        (closedBall (0 : SpatialPoint) 2) (1 / 2) ∧
      ∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖coordinatePrincipal (endChart.metricInCoordinates data) (center + scale • point) - 1‖ < epsilon ∧
        ‖coordinatePrincipal (endChart.metricInCoordinates data) (center + scale • point)‖ ≤ 3 / 2 ∧
        ‖fderiv ℝ (fun other => coordinatePrincipal (endChart.metricInCoordinates data)
          (center + scale • other)) point‖ ≤ bound := by
  obtain ⟨rate, hrate, hprincipalDecay⟩ := endChart.exists_coordinatePrincipal_derivative_decay data hdecay
  obtain ⟨bound, hbound, derivativeRadius, hderivativeRadius, hderivativeBound⟩ :=
    hprincipalDecay.exists_rescaled_bounds (by linarith)
  obtain ⟨smallRadius, _hsmallRadius, hsmall⟩ :=
    eventually_small_on_rescaled_ball (hprincipalDecay.tendsto_zero (by linarith)) hepsilon
  obtain ⟨ellipticRadius, _hellipticRadius, hellipticEnd, helliptic, hprincipal⟩ :=
    endChart.exists_tail_uniformlyElliptic data hdecay
  let radius := max 1 (max derivativeRadius (max smallRadius ellipticRadius))
  have hderivativeLe : derivativeRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hsmallLe : smallRadius ≤ radius := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hellipticLe : ellipticRadius ≤ radius := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨bound, hbound, radius, le_max_left _ _, hellipticEnd.trans hellipticLe, ?_⟩
  intro scale hscale center hcenter
  have hscaleOne : 1 ≤ scale := (le_max_left 1 _).trans hscale.le
  have hscalePositive : 0 < scale := zero_lt_one.trans_le hscaleOne
  have htail (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ellipticRadius < ‖center + scale • point‖ := by
    have hlower := (norm_affine_rescale_bounds center point scale hscalePositive.le hcenter hpoint).1
    have hs := hellipticLe.trans_lt hscale
    linarith
  refine ⟨⟨helliptic.pos, (fun point hp => helliptic.symm _ (htail point hp)),
    (fun point hp vector => helliptic.coercive _ (htail point hp) vector)⟩, ?_⟩
  intro point hpoint
  refine ⟨hsmall scale (hsmallLe.trans_lt hscale) center hcenter point hpoint,
    (hprincipal _ (htail point hpoint)).1, ?_⟩
  have hderivative := hderivativeBound scale (hderivativeLe.trans_lt hscale) center hcenter point hpoint 1 (by rfl)
  simp only [norm_iteratedFDeriv_one, fderiv_sub_const] at hderivative
  have hscalePower : scale ^ (-rate) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos zero_lt_one hscaleOne (by linarith)
  exact hderivative.trans ((mul_le_mul_of_nonneg_left hscalePower hbound.le).trans_eq (mul_one _))

theorem exists_uniform_rescaled_connection_drift_bounds (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ bound > (0 : ℝ), ∃ radius ≥ (1 : ℝ),
      ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
      ∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ order ≤ 1,
        ‖iteratedFDeriv ℝ order (fun other => scale •
          coordinateLaplacianDrift (endChart.metricInCoordinates data) (center + scale • other)) point‖ ≤ bound := by
  obtain ⟨rate, hrate, hconnection⟩ := endChart.exists_coordinateLaplacianDrift_decay data hdecay
  have hsmooth (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 1 (coordinateLaplacianDrift (endChart.metricInCoordinates data)) point := by
    have htarget : point ∈ endChart.chart.target := by simpa only [endChart.chart_target, mem_setOf_eq] using hpoint
    exact (coordinateLaplacianDrift_contDiffAt (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos.ne').of_le (by simp)
  simpa only [Real.rpow_one] using
    hconnection.exists_uniform_weighted_rescaled_bounds (by linarith) (by linarith : (1 : ℝ) ≤ rate + 1)
      endChart.radius hsmooth

theorem exists_uniform_rescaled_scalar_coefficient_bounds (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (coefficients : ScalarEquationCoefficients endChart data)
    (hdrift : DerivativeDecay 2 (1 + coefficients.beta) (coefficients.drift ∘ endChart.chart.symm))
    (hregularizer : DerivativeDecay 2 2 (coefficients.regularizer ∘ endChart.chart.symm))
    (hforcing : DerivativeDecay 2 (3 + coefficients.delta) (coefficients.forcing ∘ endChart.chart.symm)) :
    ∃ bound > (0 : ℝ), ∃ radius ≥ (1 : ℝ),
      ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
      ∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ order ≤ 2,
        ‖iteratedFDeriv ℝ order (fun other => scale *
          coefficients.drift (endChart.chart.symm (center + scale • other))) point‖ ≤ bound ∧
        ‖iteratedFDeriv ℝ order (fun other => scale ^ 2 *
          coefficients.regularizer (endChart.chart.symm (center + scale • other))) point‖ ≤ bound ∧
        ‖iteratedFDeriv ℝ order (fun other => scale ^ 3 *
          coefficients.forcing (endChart.chart.symm (center + scale • other))) point‖ ≤ bound := by
  have hsmooth (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
      (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ 2 (function ∘ endChart.chart.symm) point := by
    have htarget : point ∈ endChart.chart.target := by simpa only [endChart.chart_target, mem_setOf_eq] using hpoint
    exact (endChart.scalarInCoordinates_contDiffAt function hfunction htarget).of_le (by simp)
  obtain ⟨driftBound, hdriftBound, driftRadius, hdriftRadius, hdriftEstimate⟩ :=
    hdrift.exists_uniform_weighted_rescaled_bounds (by linarith [coefficients.beta_pos])
      (show (1 : ℝ) ≤ 1 + coefficients.beta by linarith [coefficients.beta_pos])
      endChart.radius (hsmooth coefficients.drift coefficients.drift_smooth)
  obtain ⟨regularizerBound, hregularizerBound, regularizerRadius, hregularizerRadius, hregularizerEstimate⟩ :=
    hregularizer.exists_uniform_weighted_rescaled_bounds (by norm_num) (show (2 : ℝ) ≤ 2 by rfl)
      endChart.radius (hsmooth coefficients.regularizer coefficients.regularizer_smooth)
  obtain ⟨forcingBound, hforcingBound, forcingRadius, hforcingRadius, hforcingEstimate⟩ :=
    hforcing.exists_uniform_weighted_rescaled_bounds (by linarith [coefficients.delta_pos])
      (show (3 : ℝ) ≤ 3 + coefficients.delta by linarith [coefficients.delta_pos])
      endChart.radius (hsmooth coefficients.forcing coefficients.forcing_smooth)
  let bound := driftBound + regularizerBound + forcingBound
  let radius := max driftRadius (max regularizerRadius forcingRadius)
  have hdriftLe : driftRadius ≤ radius := le_max_left _ _
  have hregularizerLe : regularizerRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hforcingLe : forcingRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨bound, by dsimp only [bound]; positivity, radius, hdriftRadius.trans hdriftLe, ?_⟩
  intro scale hscale center hcenter point hpoint order horder
  refine ⟨?_, ?_, ?_⟩
  · have h := hdriftEstimate scale (hdriftLe.trans_lt hscale) center hcenter point hpoint order horder
    simp only [Real.rpow_one, smul_eq_mul, Function.comp_apply] at h
    exact h.trans (by dsimp only [bound]; linarith)
  · have h := hregularizerEstimate scale (hregularizerLe.trans_lt hscale) center hcenter point hpoint order horder
    simp only [Real.rpow_two, smul_eq_mul, Function.comp_apply] at h
    exact h.trans (by dsimp only [bound]; linarith)
  · have h := hforcingEstimate scale (hforcingLe.trans_lt hscale) center hcenter point hpoint order horder
    have hpower : scale ^ (3 : ℝ) = scale ^ (3 : ℕ) := Real.rpow_natCast scale 3
    simp only [hpower, smul_eq_mul, Function.comp_apply] at h
    exact h.trans (by dsimp only [bound]; linarith)

end AsymptoticEnd

end

end JSPPenrose
