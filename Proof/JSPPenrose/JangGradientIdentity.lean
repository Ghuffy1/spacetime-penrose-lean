module

public import JSPPenrose.IntrinsicBochner
public import JSPPenrose.JangComparison

/-!
At a critical point of gradient energy, differentiation of the actual
regularized Jang equation converts Bochner's identity to the graph
inverse-metric contraction of the energy Hessian.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem jangMeanCurvature_smooth (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.jangMeanCurvature function) := by
  intro point
  have hgradient := data.gradient_smooth (hfunction point)
  have hlaplacian := data.laplacian_smoothAt (hfunction point)
  have hhessian := data.hessianTensor_pairing_smooth (hfunction point) hgradient hgradient
  have hinverse := ((data.jangWeight_smooth function hfunction) point).inv₀
    (data.jangWeight_pos function point).ne'
  have hformula : data.jangMeanCurvature function =
      (fun other => data.laplacian function other * (data.jangWeight function other)⁻¹ -
        data.hessianTensor function other (data.gradient function other) (data.gradient function other) *
          ((data.jangWeight function other)⁻¹) ^ 3) := by
    funext other
    simp only [jangMeanCurvature, div_eq_mul_inv, inv_pow]
  rw [hformula]
  exact (hlaplacian.mul hinverse).sub (hhessian.mul (hinverse.pow 3))

theorem jangTensorTrace_smooth (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.jangTensorTrace data.secondFundamentalForm function) := by
  intro point
  have hgradient := data.gradient_smooth (hfunction point)
  have htrace := data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
  have htensor := tensorEvaluation_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
    hgradient hgradient
  have hinverse := ((data.jangWeight_smooth function hfunction) point).inv₀
    (data.jangWeight_pos function point).ne'
  have hformula : data.jangTensorTrace data.secondFundamentalForm function =
      (fun other => data.intrinsicTrace data.secondFundamentalForm other -
        data.secondFundamentalForm other (data.gradient function other) (data.gradient function other) *
          ((data.jangWeight function other)⁻¹) ^ 2) := by
    funext other
    simp only [jangTensorTrace, div_eq_mul_inv, inv_pow]
  rw [hformula]
  exact htrace.sub (htensor.mul (hinverse.pow 2))

theorem jang_energy_identity_at_critical_point (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (parameter : ℝ)
    (hequation : ∀ᶠ other in 𝓝 point,
      data.regularizedJang data.secondFundamentalForm parameter function other = 0)
    (hcritical : mvfderiv (I := 𝓡∂ 3) (data.gradientEnergy function) point = 0) :
    data.laplacian (data.gradientEnergy function) point -
      data.hessianTensor (data.gradientEnergy function) point
        (data.gradient function point) (data.gradient function point) / data.jangWeight function point ^ 2 =
        data.intrinsicTensorNormSq (data.hessianTensor function) point +
          data.ricciValue point (data.gradient function point) (data.gradient function point) +
          data.jangWeight function point *
            mvfderiv (I := 𝓡∂ 3) (data.jangTensorTrace data.secondFundamentalForm function)
              point (data.gradient function point) +
          parameter * data.jangWeight function point *
            data.tangentNorm point (data.gradient function point) ^ 2 := by
  let gradient := data.gradient function point
  let weight := data.jangWeight function point
  let squareHessian : M → ℝ := fun other => data.hessianTensor function other
    (data.gradient function other) (data.gradient function other)
  let inverseSquare : M → ℝ := fun other =>
    (data.jangWeight function other)⁻¹ * (data.jangWeight function other)⁻¹
  have hgradient := data.gradient_smooth (hfunction point)
  have henergy := data.gradientEnergy_smooth function hfunction
  have hweight := ((data.jangWeight_smooth function hfunction) point).mdifferentiableAt (by simp)
  have hmean := ((data.jangMeanCurvature_smooth function hfunction) point).mdifferentiableAt (by simp)
  have htensor := ((data.jangTensorTrace_smooth function hfunction) point).mdifferentiableAt (by simp)
  have hsquareHessian : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) squareHessian point := (data.hessianTensor_pairing_smooth (hfunction point)
    hgradient hgradient).mdifferentiableAt (by simp)
  have hinverse : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => (data.jangWeight function x)⁻¹) point := hweight.inv (data.jangWeight_pos function point).ne'
  have hinverseSquare : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) inverseSquare point :=
    hinverse.mul hinverse
  have hzeroPairing (direction : SpatialTangent point) :
      data.hessianTensor function point direction gradient = 0 := by
    change data.hessianTensor function point direction (data.gradient function point) = 0
    rw [← data.gradientEnergy_derivative function hfunction, hcritical, _root_.zero_apply]
  have hzeroHessian : squareHessian point = 0 := hzeroPairing gradient
  have hweightDerivative : mvfderiv (I := 𝓡∂ 3) (data.jangWeight function) point gradient = 0 := by
    rw [data.jangWeight_derivative function hfunction, hzeroPairing, zero_div]
  have hinner : mvfderiv (I := 𝓡∂ 3) function point gradient =
      data.tangentNorm point gradient ^ 2 := by
    rw [← data.gradient_pairing, data.tangentNorm_sq]
  have hsquareHessianFunction : squareHessian =
      (fun other => mvfderiv (I := 𝓡∂ 3) (data.gradientEnergy function) other
        (data.gradient function other)) := by
    funext other
    exact (data.gradientEnergy_derivative function hfunction other _).symm
  have hsquareHessianDerivative : mvfderiv (I := 𝓡∂ 3) squareHessian point gradient =
      data.hessianTensor (data.gradientEnergy function) point gradient gradient := by
    have h := data.hessianTensor_apply_of_field (henergy point)
      (hgradient.mdifferentiableAt (by simp)) gradient
    rw [hcritical, _root_.zero_apply, sub_zero] at h
    rw [hsquareHessianFunction]
    exact h.symm
  have hmeanEquation : data.jangMeanCurvature function =ᶠ[𝓝 point]
      (fun other => data.jangTensorTrace data.secondFundamentalForm function other +
        parameter * function other) := by
    filter_upwards [hequation] with other hother
    unfold regularizedJang at hother
    linarith
  have hmeanDerivative := congrArg
    (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative gradient)
      (hmeanEquation.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)))
  change mvfderiv (I := 𝓡∂ 3) (data.jangMeanCurvature function) point gradient =
    mvfderiv (I := 𝓡∂ 3) (fun other => data.jangTensorTrace data.secondFundamentalForm function other +
      parameter * function other) point gradient at hmeanDerivative
  erw [mvfderiv_fun_add htensor (mdifferentiableAt_const.mul
    (hfunction.mdifferentiableAt (by simp))),
    mvfderiv_fun_mul mdifferentiableAt_const (hfunction.mdifferentiableAt (by simp))] at hmeanDerivative
  simp only [mvfderiv_const, smul_zero, add_zero, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, hinner] at hmeanDerivative
  have hidentity : (fun other => data.jangWeight function other * data.jangMeanCurvature function other +
      squareHessian other * inverseSquare other) = data.laplacian function := by
    funext other
    simp only [jangMeanCurvature, squareHessian, inverseSquare]
    field_simp [(data.jangWeight_pos function other).ne']
    ring
  have hidentityDerivative := congrArg
    (fun expression : M → ℝ => mvfderiv (I := 𝓡∂ 3) expression point gradient) hidentity
  erw [mvfderiv_fun_add (hweight.mul hmean) (hsquareHessian.mul hinverseSquare),
    mvfderiv_fun_mul hweight hmean, mvfderiv_fun_mul hsquareHessian hinverseSquare] at hidentityDerivative
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    hweightDerivative, hzeroHessian, zero_mul, mul_zero, add_zero, zero_add,
    hsquareHessianDerivative] at hidentityDerivative
  have hderivativeLaplacian : mvfderiv (I := 𝓡∂ 3) (data.laplacian function) point gradient =
      weight * (mvfderiv (I := 𝓡∂ 3) (data.jangTensorTrace data.secondFundamentalForm function)
        point gradient + parameter * data.tangentNorm point gradient ^ 2) +
          data.hessianTensor (data.gradientEnergy function) point gradient gradient / weight ^ 2 := by
    rw [← hidentityDerivative, hmeanDerivative]
    dsimp only [weight, inverseSquare]
    simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
    ring
  rw [data.bochner_identity_in_chart chart hpoint function hfunction]
  change _ - data.hessianTensor (data.gradientEnergy function) point gradient gradient / weight ^ 2 = _
  rw [hderivativeLaplacian]
  dsimp only [gradient, weight]
  ring

theorem jang_gradient_critical_maximum_inequality (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (parameter : ℝ)
    (hequation : ∀ᶠ other in 𝓝 point,
      data.regularizedJang data.secondFundamentalForm parameter function other = 0)
    (hmaximum : IsLocalMax (data.gradientEnergy function) point) :
    data.intrinsicTensorNormSq (data.hessianTensor function) point +
      data.ricciValue point (data.gradient function point) (data.gradient function point) +
      data.jangWeight function point *
        mvfderiv (I := 𝓡∂ 3) (data.jangTensorTrace data.secondFundamentalForm function)
          point (data.gradient function point) +
      parameter * data.jangWeight function point *
        data.tangentNorm point (data.gradient function point) ^ 2 ≤ 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have henergy := data.gradientEnergy_smooth function hfunction
  have hcritical := mvfderiv_eq_zero_at_interior_minimum (fun other => -data.gradientEnergy function other)
    (henergy.neg.mdifferentiableAt (by simp)) hinterior hmaximum.neg
  rw [mvfderiv_fun_neg, neg_eq_zero] at hcritical
  have hnonpositive (vector : SpatialTangent point) :
      data.hessianTensor (data.gradientEnergy function) point vector vector ≤ 0 := by
    have h := data.hessian_nonneg_at_interior_minimum (fun other => -data.gradientEnergy function other)
      henergy.neg hinterior hmaximum.neg vector
    have hneg := data.hessianTensor_affine (data.gradientEnergy function) henergy
      0 (-1) point vector vector
    simp only [zero_add, neg_one_mul] at hneg
    rw [hneg] at h
    linarith
  have hzero : MetricContraction.trace (0 : SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ) = 0 :=
    (MetricContraction.traceMap :
      (SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ) →L[ℝ] ℝ).map_zero
  have hbound := Jang.graphTrace_mono (data.hessianTensor (data.gradientEnergy function) point)
    0 (data.gradient function point) (fun vector => by
      simpa only [_root_.zero_apply] using hnonpositive vector)
  have hweight : Jang.graphWeight (data.gradient function point) = data.jangWeight function point := by
    simp only [Jang.graphWeight, jangWeight, data.tangentNorm_eq_bundle_norm]
  change data.laplacian (data.gradientEnergy function) point -
      data.hessianTensor (data.gradientEnergy function) point
        (data.gradient function point) (data.gradient function point) /
        Jang.graphWeight (data.gradient function point) ^ 2 ≤ _ at hbound
  simp only [Jang.graphTrace, hzero, _root_.zero_apply, zero_div, sub_zero] at hbound
  rw [hweight, data.jang_energy_identity_at_critical_point chart hpoint function hfunction
    parameter hequation hcritical] at hbound
  exact hbound

theorem jangTensorTrace_derivative_at_energy_critical (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hcritical : mvfderiv (I := 𝓡∂ 3) (data.gradientEnergy function) point = 0) :
    mvfderiv (I := 𝓡∂ 3) (data.jangTensorTrace data.secondFundamentalForm function)
        point (data.gradient function point) =
      mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm)
        point (data.gradient function point) -
      data.secondFundamentalDerivative point (data.gradient function point)
        (data.gradient function point) (data.gradient function point) / data.jangWeight function point ^ 2 := by
  let gradient := data.gradient function point
  let pairing : M → ℝ := fun other => data.secondFundamentalForm other
    (data.gradient function other) (data.gradient function other)
  let inverseSquare : M → ℝ := fun other =>
    (data.jangWeight function other)⁻¹ * (data.jangWeight function other)⁻¹
  have hgradient := data.gradient_smooth (hfunction point)
  have htrace := (data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).mdifferentiableAt (by simp)
  have hpairing : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) pairing point := (tensorEvaluation_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
    hgradient hgradient).mdifferentiableAt (by simp)
  have hweight := ((data.jangWeight_smooth function hfunction) point).mdifferentiableAt (by simp)
  have hinverse : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => (data.jangWeight function x)⁻¹) point := hweight.inv (data.jangWeight_pos function point).ne'
  have hinverseSquare : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) inverseSquare point := hinverse.mul hinverse
  have hacceleration : data.connection (data.gradient function) point gradient = 0 := by
    have h := data.gradientEnergy_gradient_in_chart chart hpoint function hfunction
    rw [(data.gradient_eq_zero_iff _ _).mpr hcritical] at h
    exact h.symm
  have hweightZero : mvfderiv (I := 𝓡∂ 3) (data.jangWeight function) point gradient = 0 := by
    rw [data.jangWeight_derivative function hfunction]
    change data.metric.inner point (data.connection (data.gradient function) point gradient) gradient /
      data.jangWeight function point = 0
    rw [hacceleration, map_zero, zero_apply, zero_div]
  have hinverseZero : mvfderiv (I := 𝓡∂ 3)
      (fun other => (data.jangWeight function other)⁻¹) point gradient = 0 := by
    rw [inverse_scalar_derivative hweight (data.jangWeight_pos function point).ne' gradient,
      hweightZero, mul_zero]
  have hinverseSquareZero : mvfderiv (I := 𝓡∂ 3) inverseSquare point gradient = 0 := by
    change mvfderiv (I := 𝓡∂ 3)
      (fun other => (data.jangWeight function other)⁻¹ * (data.jangWeight function other)⁻¹) point gradient = 0
    erw [mvfderiv_fun_mul hinverse hinverse]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hinverseZero, mul_zero, add_zero]
  have hpairingDerivative := data.secondFundamentalDerivative_apply gradient
    (hgradient.mdifferentiableAt (by simp)) (hgradient.mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at hpairingDerivative
  change data.secondFundamentalDerivative point gradient gradient gradient =
    mvfderiv (I := 𝓡∂ 3) pairing point gradient -
      data.secondFundamentalForm point (data.connection (data.gradient function) point gradient) gradient -
      data.secondFundamentalForm point gradient (data.connection (data.gradient function) point gradient)
    at hpairingDerivative
  rw [hacceleration, map_zero, zero_apply, map_zero, sub_zero, sub_zero] at hpairingDerivative
  have hformula : data.jangTensorTrace data.secondFundamentalForm function =
      (fun other => data.intrinsicTrace data.secondFundamentalForm other -
        pairing other * inverseSquare other) := by
    funext other
    simp only [jangTensorTrace, pairing, inverseSquare, div_eq_mul_inv, pow_two, mul_inv_rev]
  erw [hformula, mvfderiv_fun_sub htrace (hpairing.mul hinverseSquare),
    mvfderiv_fun_mul hpairing hinverseSquare]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  erw [hinverseSquareZero,mul_zero,zero_add,← hpairingDerivative]
  dsimp only [gradient, inverseSquare]
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

end

end JSPPenrose.SmoothInitialData
