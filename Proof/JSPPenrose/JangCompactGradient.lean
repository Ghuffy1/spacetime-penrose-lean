module

public import JSPPenrose.JangGradientIdentity
public import JSPPenrose.InteriorEllipticChart

/-!
The critical-point identity bounds a gradient-energy maximum by the
capillarity parameter and background Ricci and tensor-derivative bounds.
Compact maximum selection then gives a global gradient estimate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem jang_gradient_bound_at_local_maximum (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (parameter : ℝ) (hparameter : 0 < parameter)
    (hequation : ∀ᶠ other in 𝓝 point,
      data.regularizedJang data.secondFundamentalForm parameter function other = 0)
    (hmaximum : IsLocalMax (data.gradientEnergy function) point)
    (ricciBound derivativeBound : ℝ) (hricciBound : 0 ≤ ricciBound) (hderivativeBound : 0 ≤ derivativeBound)
    (hricci : ∀ vector : SpatialTangent point,
      -ricciBound * data.tangentNorm point vector ^ 2 ≤ data.ricciValue point vector vector)
    (htrace : ∀ vector : SpatialTangent point,
      |mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) point vector| ≤
        derivativeBound * data.tangentNorm point vector)
    (htensor : ∀ vector : SpatialTangent point,
      |data.secondFundamentalDerivative point vector vector vector| ≤
        derivativeBound * data.tangentNorm point vector ^ 3) :
    data.tangentNorm point (data.gradient function point) ≤
      (ricciBound + 2 * derivativeBound) / parameter := by
  let gradient := data.gradient function point
  let magnitude := data.tangentNorm point gradient
  let weight := data.jangWeight function point
  have hmagnitude : 0 ≤ magnitude := data.tangentNorm_nonneg _ _
  have hweight : 0 < weight := data.jangWeight_pos function point
  have hsquare : weight ^ 2 = 1 + magnitude ^ 2 := Real.sq_sqrt (by positivity)
  have hmagnitudeWeight : magnitude ≤ weight := by nlinarith
  have hcritical := mvfderiv_eq_zero_at_interior_minimum (fun other => -data.gradientEnergy function other)
    ((data.gradientEnergy_smooth function hfunction).neg.mdifferentiableAt (by simp))
    hinterior hmaximum.neg
  rw [mvfderiv_fun_neg, neg_eq_zero] at hcritical
  have hformula := data.jangTensorTrace_derivative_at_energy_critical chart hpoint function hfunction hcritical
  have htraceLower := (abs_le.mp (htrace gradient)).1
  have htensorUpper := (abs_le.mp (htensor gradient)).2
  have htensorQuotient : data.secondFundamentalDerivative point gradient gradient gradient / weight ^ 2 ≤
      derivativeBound * magnitude := by
    apply (div_le_iff₀ (sq_pos_of_pos hweight)).2
    calc
      _ ≤ derivativeBound * magnitude ^ 3 := htensorUpper
      _ ≤ derivativeBound * magnitude * weight ^ 2 := by
        rw [hsquare]
        linarith only [mul_nonneg hderivativeBound hmagnitude]
  have hsourceLower : -(2 * derivativeBound * magnitude) ≤
      mvfderiv (I := 𝓡∂ 3) (data.jangTensorTrace data.secondFundamentalForm function) point gradient := by
    rw [hformula]
    linarith
  have hmaximumInequality := data.jang_gradient_critical_maximum_inequality chart hpoint hinterior
    function hfunction parameter hequation hmaximum
  have hhessian := data.intrinsicTensorNormSq_nonneg (data.hessianTensor function) point
  have hricciLower := hricci gradient
  have hsourceWeighted := mul_le_mul_of_nonneg_left hsourceLower hweight.le
  have hricciWeighted : -ricciBound * weight * magnitude ≤
      data.ricciValue point gradient gradient := by
    calc
      _ ≤ -ricciBound * magnitude ^ 2 := by
        nlinarith [mul_nonneg hricciBound (mul_nonneg hmagnitude (sub_nonneg.mpr hmagnitudeWeight))]
      _ ≤ _ := hricciLower
  by_cases hzero : magnitude = 0
  · change magnitude ≤ _
    rw [hzero]
    positivity
  have hpositive : 0 < magnitude := lt_of_le_of_ne hmagnitude (Ne.symm hzero)
  have hnonpositive : weight * magnitude * (parameter * magnitude - (ricciBound + 2 * derivativeBound)) ≤ 0 := by
    change data.intrinsicTensorNormSq (data.hessianTensor function) point +
      data.ricciValue point gradient gradient + weight *
        mvfderiv (I := 𝓡∂ 3) (data.jangTensorTrace data.secondFundamentalForm function) point gradient +
      parameter * weight * magnitude ^ 2 ≤ 0 at hmaximumInequality
    nlinarith
  have hscalar : parameter * magnitude - (ricciBound + 2 * derivativeBound) ≤ 0 := by
    by_contra hpositiveScalar
    exact (not_lt_of_ge hnonpositive)
      (mul_pos (mul_pos hweight hpositive) (lt_of_not_ge hpositiveScalar))
  change magnitude ≤ _
  exact (le_div_iff₀ hparameter).2 (by linarith)

theorem jang_gradient_bound_on_compact (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region)
    (hinterior : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (parameter : ℝ) (hparameter : 0 < parameter)
    (hequation : ∀ point ∈ interior region,
      data.regularizedJang data.secondFundamentalForm parameter function point = 0)
    (boundaryBound ricciBound derivativeBound : ℝ)
    (hboundaryBound : 0 ≤ boundaryBound) (hricciBound : 0 ≤ ricciBound)
    (hderivativeBound : 0 ≤ derivativeBound)
    (hboundary : ∀ point ∈ region, point ∉ interior region →
      data.tangentNorm point (data.gradient function point) ≤ boundaryBound)
    (hricci : ∀ point ∈ interior region, ∀ vector : SpatialTangent point,
      -ricciBound * data.tangentNorm point vector ^ 2 ≤ data.ricciValue point vector vector)
    (htrace : ∀ point ∈ interior region, ∀ vector : SpatialTangent point,
      |mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) point vector| ≤
        derivativeBound * data.tangentNorm point vector)
    (htensor : ∀ point ∈ interior region, ∀ vector : SpatialTangent point,
      |data.secondFundamentalDerivative point vector vector vector| ≤
        derivativeBound * data.tangentNorm point vector ^ 3) :
    ∀ point ∈ region, data.tangentNorm point (data.gradient function point) ≤
      max boundaryBound ((ricciBound + 2 * derivativeBound) / parameter) := by
  intro point hpoint
  obtain ⟨maximum, hmaximumRegion, hmaximum⟩ := hcompact.exists_isMaxOn ⟨point, hpoint⟩
    (data.gradientEnergy_smooth function hfunction).continuous.continuousOn
  have hmaximumBound : data.tangentNorm maximum (data.gradient function maximum) ≤
      max boundaryBound ((ricciBound + 2 * derivativeBound) / parameter) := by
    by_cases hmaximumInterior : maximum ∈ interior region
    · have hequationNear : ∀ᶠ other in 𝓝 maximum,
          data.regularizedJang data.secondFundamentalForm parameter function other = 0 := by
        filter_upwards [isOpen_interior.mem_nhds hmaximumInterior] with other hother
        exact hequation other hother
      have hbound := data.jang_gradient_bound_at_local_maximum (interiorSmoothCoordinateChart maximum)
        (mem_interiorSmoothCoordinateChart_source (hinterior maximum hmaximumInterior))
        (hinterior maximum hmaximumInterior) function hfunction parameter hparameter hequationNear
        (hmaximum.isLocalMax (mem_interior_iff_mem_nhds.mp hmaximumInterior))
        ricciBound derivativeBound hricciBound hderivativeBound
        (hricci maximum hmaximumInterior) (htrace maximum hmaximumInterior) (htensor maximum hmaximumInterior)
      exact hbound.trans (le_max_right _ _)
    · exact (hboundary maximum hmaximumRegion hmaximumInterior).trans (le_max_left _ _)
  have henergyOrder : data.gradientEnergy function point ≤ data.gradientEnergy function maximum := hmaximum hpoint
  have hnormOrder : data.tangentNorm point (data.gradient function point) ≤
      data.tangentNorm maximum (data.gradient function maximum) := by
    unfold gradientEnergy at henergyOrder
    rw [← data.tangentNorm_sq, ← data.tangentNorm_sq] at henergyOrder
    nlinarith [data.tangentNorm_nonneg point (data.gradient function point),
      data.tangentNorm_nonneg maximum (data.gradient function maximum)]
  exact hnormOrder.trans hmaximumBound

end

end JSPPenrose.SmoothInitialData
