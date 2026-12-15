module

public import JSPPenrose.FiniteScalarCalculus
public import JSPPenrose.NeumannComparison

/-!
Minimum principles and scalar comparison require C2 regularity only in
a neighborhood of the minimizing point. The statements for a compact
domain use continuity on that domain and local C2 regularity inside it.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem gradient_sub_at (data : SmoothInitialData M) (first second : M → ℝ) (point : M)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point) :
    data.gradient (fun other => first other - second other) point =
      data.gradient first point - data.gradient second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_fun_sub hfirst hsecond, map_sub]

theorem hessianTensor_sub_at (data : SmoothInitialData M) (first second : M → ℝ) (point : M)
    (hfirst : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 first point)
    (hsecond : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 second point)
    (direction vector : SpatialTangent point) :
    data.hessianTensor (fun other => first other - second other) point direction vector =
      data.hessianTensor first point direction vector - data.hessianTensor second point direction vector := by
  have hfirstNear := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hfirst
  have hsecondNear := (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hsecond
  have hgradient : ∀ᶠ other in 𝓝 point,
      data.gradient (fun other => first other - second other) other =
        (data.gradient first + fun other => (-1 : ℝ) • data.gradient second other) other := by
    filter_upwards [hfirstNear, hsecondNear] with other hf hs
    rw [data.gradient_sub_at first second other (hf.mdifferentiableAt (by norm_num))
      (hs.mdifferentiableAt (by norm_num))]
    simp only [Pi.add_apply, neg_one_smul, sub_eq_add_neg]
  have hfirstGradient := data.gradient_contMDiffAt_one hfirst
  have hsecondGradient := data.gradient_contMDiffAt_one hsecond
  have hnegativeGradient : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other ((-1 : ℝ) • data.gradient second other)) point :=
    contMDiffAt_const.smul_section hsecondGradient
  have hfirstDiff := hfirstGradient.mdifferentiableAt (by norm_num)
  have hsecondDiff := hsecondGradient.mdifferentiableAt (by norm_num)
  have hnegativeDiff : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other ((-1 : ℝ) • data.gradient second other)) point :=
    hnegativeGradient.mdifferentiableAt (by norm_num)
  have hconnection := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((data.gradient_contMDiffAt_one (hfirst.sub hsecond)).mdifferentiableAt (by norm_num))
    ((hfirstGradient.add_section hnegativeGradient).mdifferentiableAt (by norm_num))
    (by simp) hgradient
  have hadd := data.connection.isCovariantDerivativeOnUniv.add hfirstDiff hnegativeDiff
  have hnegative := data.connection.isCovariantDerivativeOnUniv.smul_const (-1) hsecondDiff
  change data.connection (fun other => (-1 : ℝ) • data.gradient second other) point =
    (-1 : ℝ) • data.connection (data.gradient second) point at hnegative
  simp only [hessianTensor]
  change data.metric.inner point
      (data.connection (data.gradient (fun other => first other - second other)) point direction) vector = _
  rw [hconnection, hadd, hnegative]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
  ring

theorem laplacian_sub_at (data : SmoothInitialData M) (first second : M → ℝ) (point : M)
    (hfirst : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 first point)
    (hsecond : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 second point) :
    data.laplacian (fun other => first other - second other) point =
      data.laplacian first point - data.laplacian second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum first point basis,
    data.laplacian_eq_sum second point basis]
  simp_rw [data.hessianTensor_sub_at first second point hfirst hsecond]
  rw [Finset.sum_sub_distrib]

theorem hessian_nonneg_at_interior_minimum_of_contMDiffAt_two (data : SmoothInitialData M)
    (function : M → ℝ) {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hminimum : IsLocalMin function point) (vector : SpatialTangent point) :
    0 ≤ data.hessianTensor function point vector vector := by
  let field : SpatialVectorField M := extend SpatialPoint vector
  let directional : M → ℝ := fun other => mvfderiv (I := 𝓡∂ 3) function other (field other)
  have hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint vector
  obtain ⟨curve, hcurveZero, hcurve⟩ := exists_isMIntegralCurveAt_of_contMDiffAt
    (I := 𝓡∂ 3) (v := field) (0 : ℝ) (hfield.of_le (by simp)) hinterior
  have hregularNear : ∀ᶠ other in 𝓝 (curve 0), ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function other := by
    rw [hcurveZero]
    exact (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hfunction
  have hfirstDerivative : deriv (function ∘ curve) =ᶠ[𝓝 (0 : ℝ)] directional ∘ curve := by
    filter_upwards [hcurve, hcurve.continuousAt.eventually hregularNear] with time htime hregular
    exact (hasDerivAt_scalar_comp_curve (hregular.mdifferentiableAt (by norm_num)) htime).deriv
  have hdirectional : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 directional point :=
    hfunction.mvfderiv (hfield.of_le (by simp)) (by norm_num)
  have hsecond := hasDerivAt_scalar_comp_curve
    (show MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) directional (curve 0) by
      rw [hcurveZero]
      exact hdirectional.mdifferentiableAt (by norm_num)) hcurve.hasMFDerivAt
  have hsecondValue : deriv (deriv (function ∘ curve)) 0 =
      mvfderiv (I := 𝓡∂ 3) directional point vector := by
    rw [hfirstDerivative.deriv_eq]
    have h := hsecond.deriv
    rw [hcurveZero] at h
    simpa only [field, extend_apply_self] using h
  have hminimumCurve : IsLocalMin (function ∘ curve) 0 := by
    have h := hminimum
    rw [← hcurveZero] at h
    exact h.comp_continuous hcurve.continuousAt
  have hcontinuous : ContinuousAt function (curve 0) := by
    rw [hcurveZero]
    exact hfunction.continuousAt
  have hsecondNonnegative := deriv_deriv_nonneg_of_local_minimum hminimumCurve
    (hcontinuous.comp hcurve.continuousAt)
  have hcritical := mvfderiv_eq_zero_at_interior_minimum function
    (hfunction.mdifferentiableAt (by norm_num)) hinterior hminimum
  have hformula := data.hessianTensor_apply_of_contMDiffAt_two hfunction
    (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint vector) vector
  simp only [extend_apply_self, hcritical, zero_apply, sub_zero] at hformula
  rw [hformula]
  exact hsecondValue ▸ hsecondNonnegative

theorem laplacian_nonneg_at_interior_minimum_of_contMDiffAt_two (data : SmoothInitialData M)
    (function : M → ℝ) {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point) (hminimum : IsLocalMin function point) :
    0 ≤ data.laplacian function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum function point basis]
  exact Finset.sum_nonneg fun index _ =>
    data.hessian_nonneg_at_interior_minimum_of_contMDiffAt_two function hfunction hinterior hminimum (basis index)

theorem nonnegative_on_compact_of_laplacian_neg_on (data : SmoothInitialData M)
    (function : M → ℝ) (domain : Set M) (hcompact : IsCompact domain)
    (hcontinuous : ContinuousOn function domain)
    (hsmooth : ∀ point ∈ interior domain, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (houter : ∀ point ∈ domain, point ∉ interior domain → 0 ≤ function point)
    (hneumann : ∀ point : BoundaryPoint M, point.val ∈ interior domain →
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0)
    (hlaplacian : ∀ point ∈ interior domain, (𝓡∂ 3).IsInteriorPoint point →
      data.laplacian function point < 0) :
    ∀ point ∈ domain, 0 ≤ function point := by
  intro point hpoint
  by_contra hnonnegative
  have hnegative : function point < 0 := lt_of_not_ge hnonnegative
  obtain ⟨minimum, hminimumDomain, hminimum⟩ :=
    hcompact.exists_isMinOn ⟨point, hpoint⟩ hcontinuous
  have hvalue : function minimum < 0 := (hminimum hpoint).trans_lt hnegative
  have hminimumInterior : minimum ∈ interior domain := by
    by_contra hout
    exact (not_lt_of_ge (houter minimum hminimumDomain hout)) hvalue
  have hlocal := hminimum.isLocalMin (mem_interior_iff_mem_nhds.mp hminimumInterior)
  have hintrinsic : (𝓡∂ 3).IsInteriorPoint minimum := by
    apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint minimum).mpr
    intro hboundary
    let boundaryPoint : BoundaryPoint M := ⟨minimum, hboundary⟩
    have hderivative := data.inwardDerivative_nonneg_at_local_minimum function boundaryPoint
      ((hsmooth minimum hminimumInterior).mdifferentiableAt (by norm_num)) hlocal
    exact (not_lt_of_ge hderivative) (hneumann boundaryPoint hminimumInterior)
  have hnonnegativeLaplacian := data.laplacian_nonneg_at_interior_minimum_of_contMDiffAt_two
    function (hsmooth minimum hminimumInterior) hintrinsic hlocal
  exact (not_lt_of_ge hnonnegativeLaplacian) (hlaplacian minimum hminimumInterior hintrinsic)

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem operator_le_at_difference_minimum_of_contMDiffAt_two
    (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ) (point : M)
    (hsubsolution : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 subsolution point)
    (hsupersolution : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 supersolution point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hminimum : IsLocalMin (fun other => supersolution other - subsolution other) point) :
    data.laplacian subsolution point + data.regularizedLaplacianSource subsolution
        coefficients.drift coefficients.regularizer coefficients.forcing point ≤
      data.laplacian supersolution point + data.regularizedLaplacianSource supersolution
        coefficients.drift coefficients.regularizer coefficients.forcing point := by
  have hgradient := data.gradient_eq_zero_at_interior_minimum
    (fun other => supersolution other - subsolution other)
    ((hsupersolution.sub hsubsolution).mdifferentiableAt (by norm_num)) hinterior hminimum
  rw [data.gradient_sub_at supersolution subsolution point
    (hsupersolution.mdifferentiableAt (by norm_num)) (hsubsolution.mdifferentiableAt (by norm_num)),
    sub_eq_zero] at hgradient
  have hlaplacian := data.laplacian_nonneg_at_interior_minimum_of_contMDiffAt_two
    (fun other => supersolution other - subsolution other) (hsupersolution.sub hsubsolution)
    hinterior hminimum
  rw [data.laplacian_sub_at supersolution subsolution point hsupersolution hsubsolution] at hlaplacian
  have hsource : data.regularizedLaplacianSource supersolution coefficients.drift coefficients.regularizer
      coefficients.forcing point = data.regularizedLaplacianSource subsolution coefficients.drift
        coefficients.regularizer coefficients.forcing point := by
    simp only [SmoothInitialData.regularizedLaplacianSource,
      SmoothInitialData.regularizedGradientNorm, hgradient]
  linarith

theorem comparison_on_compact_outside_core_on
    (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ) (domain core : Set M) (hcompact : IsCompact domain)
    (hsubcontinuous : ContinuousOn subsolution domain)
    (hsupercontinuous : ContinuousOn supersolution domain)
    (hsubsolution : ∀ point ∈ interior domain, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 subsolution point)
    (hsupersolution : ∀ point ∈ interior domain, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 supersolution point)
    (hcore : ∀ point ∈ domain ∩ core, subsolution point ≤ supersolution point)
    (houter : ∀ point ∈ domain, point ∉ interior domain → subsolution point ≤ supersolution point)
    (hinterior : ∀ point ∈ interior domain, point ∉ core → (𝓡∂ 3).IsInteriorPoint point)
    (hsuboperator : ∀ point ∈ interior domain, point ∉ core →
      0 ≤ data.laplacian subsolution point + data.regularizedLaplacianSource subsolution
        coefficients.drift coefficients.regularizer coefficients.forcing point)
    (hsuperoperator : ∀ point ∈ interior domain, point ∉ core →
      data.laplacian supersolution point + data.regularizedLaplacianSource supersolution
        coefficients.drift coefficients.regularizer coefficients.forcing point < 0) :
    ∀ point ∈ domain, subsolution point ≤ supersolution point := by
  intro point hpoint
  by_contra horder
  have hnegative : supersolution point - subsolution point < 0 := by linarith
  obtain ⟨minimum, hminimumDomain, hminimum⟩ := hcompact.exists_isMinOn ⟨point, hpoint⟩
    (hsupercontinuous.sub hsubcontinuous)
  have hvalue : supersolution minimum - subsolution minimum < 0 :=
    (hminimum hpoint).trans_lt hnegative
  have hminimumInterior : minimum ∈ interior domain := by
    by_contra hout
    have := houter minimum hminimumDomain hout
    linarith
  have hminimumOutside : minimum ∉ core := by
    intro hin
    have := hcore minimum ⟨hminimumDomain, hin⟩
    linarith
  have hlocal := hminimum.isLocalMin (mem_interior_iff_mem_nhds.mp hminimumInterior)
  have hcomparison := coefficients.operator_le_at_difference_minimum_of_contMDiffAt_two
    subsolution supersolution minimum (hsubsolution minimum hminimumInterior)
    (hsupersolution minimum hminimumInterior) (hinterior minimum hminimumInterior hminimumOutside) hlocal
  have hsub := hsuboperator minimum hminimumInterior hminimumOutside
  have hsuper := hsuperoperator minimum hminimumInterior hminimumOutside
  linarith

end ScalarEquationCoefficients

end

end JSPPenrose
