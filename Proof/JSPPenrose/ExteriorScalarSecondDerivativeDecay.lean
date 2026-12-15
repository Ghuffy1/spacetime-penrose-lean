module

public import JSPPenrose.RegularizedHessianBound
public import JSPPenrose.ExteriorScalarFirstDerivativeDecay
public import JSPPenrose.RescaledCoefficientBounds
public import JSPPenrose.DerivativeDecayFromRescaling
public import JSPPenrose.ActualSmoothScalarExistence

/-!
The value-decaying smooth scalar has second derivative decay on the
asymptotically flat end. All local estimates use fixed normalized balls.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter MeasureTheory Metric Set Manifold
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem second_derivative_decay_of_regularized_equation
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data)
    (hdrift : DerivativeDecay 2 (1 + coefficients.beta) (coefficients.drift ∘ endChart.chart.symm))
    (hregularizer : DerivativeDecay 2 2 (coefficients.regularizer ∘ endChart.chart.symm))
    (hforcing : DerivativeDecay 2 (3 + coefficients.delta) (coefficients.forcing ∘ endChart.chart.symm))
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hvalue : DerivativeDecay 0 1 (function ∘ endChart.chart.symm))
    (hequation : ∀ point, -data.laplacian function point =
      data.regularizedLaplacianSource function coefficients.drift coefficients.regularizer coefficients.forcing point) :
    DerivativeDecay 2 1 (function ∘ endChart.chart.symm) := by
  have hfirst := first_derivative_decay_of_regularized_equation endChart data coefficients
    hdecay hdrift hregularizer hforcing function hfunction hvalue hequation
  obtain ⟨principalBound, hprincipalBound, principalRadius, hprincipalRadius, hprincipalEnd, hprincipal⟩ :=
    endChart.exists_uniform_rescaled_principal_bounds data hdecay (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨driftBound, hdriftBound, driftRadius, hdriftRadius, hdriftEstimate⟩ :=
    endChart.exists_uniform_rescaled_connection_drift_bounds data hdecay
  obtain ⟨scalarBound, hscalarBound, scalarRadius, hscalarRadius, hscalarEstimate⟩ :=
    endChart.exists_uniform_rescaled_scalar_coefficient_bounds data coefficients hdrift hregularizer hforcing
  obtain ⟨valueBound, hvalueBound, valueRadius, hvalueRadius, hvalueEstimate⟩ := hvalue
  let bound := 2 + principalBound + driftBound + scalarBound + valueBound
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hprincipalLe : principalBound ≤ bound := by dsimp [bound]; linarith
  have hdriftLe : driftBound ≤ bound := by dsimp [bound]; linarith
  have hscalarLe : scalarBound ≤ bound := by dsimp [bound]; linarith
  have hvalueLe : valueBound ≤ bound := by dsimp [bound]; linarith
  have hoperatorLe : (3 / 2 : ℝ) ≤ bound := by dsimp [bound]; linarith
  let radius := max principalRadius (max driftRadius (max scalarRadius valueRadius))
  have hprincipalRadiusLe : principalRadius ≤ radius := le_max_left _ _
  have hdriftRadiusLe : driftRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hscalarRadiusLe : scalarRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hvalueRadiusLe : valueRadius ≤ radius :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hradius : 0 ≤ radius := zero_le_one.trans (hprincipalRadius.trans hprincipalRadiusLe)
  obtain ⟨constant, hconstant, hestimate⟩ :=
    CompactFlatHessian.exists_uniform_regularized_second_derivative (1 / 2) bound (by norm_num) hbound
  apply second_derivative_decay_of_rescaled_bound (function ∘ endChart.chart.symm) hfirst
    endChart.radius (fun point hpoint =>
      (endChart.scalarInCoordinates_contDiffAt function hfunction
        (by simpa only [endChart.chart_target, mem_setOf_eq] using hpoint)).of_le (by simp))
    constant radius hconstant hradius
  intro scale hscale center hcenter
  have hscaleOne : 1 ≤ scale := (hprincipalRadius.trans hprincipalRadiusLe).trans hscale.le
  have hscalePositive : 0 < scale := zero_lt_one.trans_le hscaleOne
  let affine := fun point : SpatialPoint => center + scale • point
  let matrix := fun point => (endChart.metricInCoordinates data (affine point))⁻¹
  let transport := fun point => scale • coordinateLaplacianDrift (endChart.metricInCoordinates data) (affine point)
  let weight := fun point => scale * coefficients.drift (endChart.chart.symm (affine point))
  let regularizer := fun point => scale ^ 2 * coefficients.regularizer (endChart.chart.symm (affine point))
  let forcing := fun point => scale ^ 3 * coefficients.forcing (endChart.chart.symm (affine point))
  let normalized := rescaledCoordinateScalar (function ∘ endChart.chart.symm) center scale
  have hnormLower (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      2 * scale ≤ ‖affine point‖ :=
    (norm_affine_rescale_bounds center point scale hscalePositive.le hcenter hpoint).1
  have htarget (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      affine point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    have hend := hprincipalEnd.trans_lt (hprincipalRadiusLe.trans_lt hscale)
    change endChart.radius < ‖affine point‖
    linarith [hnormLower point hpoint]
  have haffine (point : SpatialPoint) : ContDiffAt ℝ (⊤ : ℕ∞) affine point := by
    have hscaledIdentity : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other : SpatialPoint => scale • other) point :=
      ContDiffAt.const_smul scale contDiffAt_id
    exact contDiffAt_const.add hscaledIdentity
  have hmatrix (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) matrix point := by
    have hinverse := contDiffAt_tensor_inverse (endChart.metricInCoordinates_contDiffAt data (htarget point hpoint))
      (endChart.metricInCoordinates_posDef data (htarget point hpoint)).det_pos.ne'
    exact hinverse.comp point (haffine point)
  have htransport (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ 1 transport point := by
    have hconnection := coordinateLaplacianDrift_contDiffAt
      (endChart.metricInCoordinates_contDiffAt data (htarget point hpoint))
      (endChart.metricInCoordinates_posDef data (htarget point hpoint)).det_pos.ne'
    have hconnectionCompose : ContDiffAt ℝ 1
        (fun other => coordinateLaplacianDrift (endChart.metricInCoordinates data) (affine other)) point :=
      (hconnection.comp point (haffine point)).of_le (by simp)
    exact ContDiffAt.const_smul scale hconnectionCompose
  have hscalarSmooth (scalar : M → ℝ) (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
      (factor : ℝ) (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ 1 (fun other => factor * scalar (endChart.chart.symm (affine other))) point :=
    (contDiffAt_const.mul ((endChart.scalarInCoordinates_contDiffAt scalar hscalar (htarget point hpoint)).comp
      point (haffine point))).of_le (by simp)
  have hnormalized (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) normalized point :=
    contDiffAt_const.mul ((endChart.scalarInCoordinates_contDiffAt function hfunction (htarget point hpoint)).comp
      point (haffine point))
  have hcoefficientEstimates := hprincipal scale (hprincipalRadiusLe.trans_lt hscale) center hcenter
  have htransportEstimate := hdriftEstimate scale (hdriftRadiusLe.trans_lt hscale) center hcenter
  have hscalarEstimates := hscalarEstimate scale (hscalarRadiusLe.trans_lt hscale) center hcenter
  have hnormalizedBound (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      |normalized point| ≤ bound := by
    have hfar : valueRadius < ‖affine point‖ := by
      have h := hvalueRadiusLe.trans_lt hscale
      linarith [hnormLower point hpoint]
    have h := hvalueEstimate 0 le_rfl (affine point) hfar
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Real.norm_eq_abs] at h
    have hnormPositive : 0 < ‖affine point‖ := hvalueRadius.trans hfar
    rw [Real.rpow_neg_one] at h
    have hscaled := mul_le_mul_of_nonneg_left h hscalePositive.le
    have hscaleNorm : scale / ‖affine point‖ ≤ 1 :=
      (div_le_one hnormPositive).mpr (by linarith [hnormLower point hpoint])
    have hratio := mul_le_mul_of_nonneg_left hscaleNorm hvalueBound.le
    change |scale * function (endChart.chart.symm (affine point))| ≤ bound
    rw [abs_mul, abs_of_pos hscalePositive]
    calc
      _ ≤ scale * (valueBound * ‖affine point‖⁻¹) := hscaled
      _ = valueBound * (scale / ‖affine point‖) := by ring
      _ ≤ valueBound := by simpa only [mul_one] using hratio
      _ ≤ bound := hvalueLe
  have hresult := hestimate matrix transport weight regularizer forcing normalized
    hmatrix htransport
    (hscalarSmooth coefficients.drift coefficients.drift_smooth scale)
    (hscalarSmooth coefficients.regularizer coefficients.regularizer_smooth (scale ^ 2))
    (hscalarSmooth coefficients.forcing coefficients.forcing_smooth (scale ^ 3)) hnormalized
    (fun point hpoint => mul_ne_zero (pow_ne_zero 2 hscalePositive.ne')
      (coefficients.regularizer_pos (endChart.chart.symm (affine point))).ne')
    (fun point hpoint vector => hcoefficientEstimates.1.coercive point hpoint vector)
    (fun point hpoint => (hcoefficientEstimates.2 point hpoint).1.le)
    (fun point hpoint => ((hcoefficientEstimates.2 point hpoint).2.1).trans hoperatorLe)
    (fun point hpoint => ((hcoefficientEstimates.2 point hpoint).2.2).trans hprincipalLe)
    (fun point hpoint => by
      have h := htransportEstimate point hpoint 0 (by norm_num)
      simpa only [norm_iteratedFDeriv_zero] using h.trans hdriftLe)
    (fun point hpoint => by
      have h := htransportEstimate point hpoint 1 le_rfl
      simpa only [norm_iteratedFDeriv_one] using h.trans hdriftLe)
    (fun point hpoint => by
      have h := (hscalarEstimates point hpoint 0 (by norm_num)).1
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.trans hscalarLe)
    (fun point hpoint => by
      have h := (hscalarEstimates point hpoint 1 (by norm_num)).1
      simpa only [norm_iteratedFDeriv_one] using h.trans hscalarLe)
    (fun point hpoint => by
      have h := (hscalarEstimates point hpoint 0 (by norm_num)).2.1
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.trans hscalarLe)
    (fun point hpoint => by
      have h := (hscalarEstimates point hpoint 1 (by norm_num)).2.1
      simpa only [norm_iteratedFDeriv_one] using h.trans hscalarLe)
    (fun point hpoint => by
      have h := (hscalarEstimates point hpoint 0 (by norm_num)).2.2
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.trans hscalarLe)
    (fun point hpoint => by
      have h := (hscalarEstimates point hpoint 1 (by norm_num)).2.2
      simpa only [norm_iteratedFDeriv_one] using h.trans hscalarLe)
    hnormalizedBound
    (by
      have hzero : (0 : SpatialPoint) ∈ closedBall (0 : SpatialPoint) 2 := mem_closedBall_self (by norm_num)
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.posDef_inv_iff.mpr (endChart.metricInCoordinates_posDef data (htarget 0 hzero))).isHermitian)
    (fun point hpoint => by
      simpa only [matrix, transport, normalized, affine, weight, regularizer, forcing,
        coordinatePrincipal, RegularizedNorm.weightedCoordinateSource, one_mul] using
        endChart.rescaled_intrinsic_regularized_equation data function coefficients.drift
          coefficients.regularizer coefficients.forcing center scale hscalePositive point
          (htarget point hpoint) (hfunction.of_le (by simp)) (hequation _))
  exact hresult

end

end JSPPenrose.AsymptoticEnd
