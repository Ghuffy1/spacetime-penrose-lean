module

public import JSPPenrose.RegularizedExteriorBarrier
public import JSPPenrose.ScalarPositivity

/-!
Scaling and comparison for the regularized scalar operator. The strict
exterior supersolution can be multiplied by any factor at least one.
The minimum principle then compares it with a subsolution, using the
actual metric Hessian and the source-difference identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Filter Manifold Module Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem hessianTensor_sub (data : SmoothInitialData M) (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (point : M) (direction vector : SpatialTangent point) :
    data.hessianTensor (fun x => first x - second x) point direction vector =
      data.hessianTensor first point direction vector - data.hessianTensor second point direction vector := by
  have hgradient : data.gradient (fun x => first x - second x) =
      data.gradient first + (fun x => (-1 : ℝ) • data.gradient second x) := by
    funext x
    rw [data.gradient_sub first second hfirst hsecond x]
    simp only [Pi.add_apply, neg_one_smul, sub_eq_add_neg]
  have hfirstDiff := (data.gradient_smooth (hfirst.contMDiffAt (x := point))).mdifferentiableAt (by simp)
  have hsecondDiff := (data.gradient_smooth (hsecond.contMDiffAt (x := point))).mdifferentiableAt (by simp)
  have hnegativeDiff : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x ((-1 : ℝ) • data.gradient second x)) point :=
    (contMDiffAt_const.smul_section (data.gradient_smooth (hsecond.contMDiffAt (x := point)))).mdifferentiableAt
      (by simp)
  have hadd := data.connection.isCovariantDerivativeOnUniv.add hfirstDiff hnegativeDiff
  have hnegative := data.connection.isCovariantDerivativeOnUniv.smul_const (-1) hsecondDiff
  change data.connection (fun x => (-1 : ℝ) • data.gradient second x) point =
    (-1 : ℝ) • data.connection (data.gradient second) point at hnegative
  simp only [hessianTensor, hgradient]
  change data.metric.inner point
      (data.connection (data.gradient first + (fun x => (-1 : ℝ) • data.gradient second x)) point direction) vector = _
  rw [hadd, hnegative]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
  ring

theorem laplacian_sub (data : SmoothInitialData M) (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) (point : M) :
    data.laplacian (fun x => first x - second x) point =
      data.laplacian first point - data.laplacian second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum first point basis,
    data.laplacian_eq_sum second point basis]
  simp_rw [data.hessianTensor_sub first second hfirst hsecond point]
  rw [Finset.sum_sub_distrib]

theorem regularizedGradientNorm_affine_le (data : SmoothInitialData M)
    (function regularizer : M → ℝ) (constant scalar : ℝ) (hscalar : 1 ≤ scalar)
    (point : M) (hdiff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.regularizedGradientNorm (fun x => constant + scalar * function x) regularizer point ≤
      scalar * data.regularizedGradientNorm function regularizer point := by
  have hnonnegative : 0 ≤ scalar := zero_le_one.trans hscalar
  have hnormSquare : (data.regularizedGradientNorm function regularizer point) ^ 2 =
      data.tangentNorm point (data.gradient function point) ^ 2 + regularizer point ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change Real.sqrt (data.tangentNorm point
      (data.gradient (fun x => constant + scalar * function x) point) ^ 2 + regularizer point ^ 2) ≤ _
  rw [data.gradient_affine hdiff constant scalar, data.tangentNorm_smul, abs_of_nonneg hnonnegative]
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg hnonnegative (Real.sqrt_nonneg _)
  · have hregularizerSquare := mul_nonneg
      (show 0 ≤ scalar ^ 2 - 1 by nlinarith) (sq_nonneg (regularizer point))
    nlinarith

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem source_affine_le (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (constant scalar : ℝ) (hscalar : 1 ≤ scalar)
    (point : M) (hdiff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.regularizedLaplacianSource (fun x => constant + scalar * function x)
        coefficients.drift coefficients.regularizer coefficients.forcing point ≤
      scalar * data.regularizedLaplacianSource function
        coefficients.drift coefficients.regularizer coefficients.forcing point := by
  have hdrift : 0 ≤ coefficients.drift point :=
    (Real.sqrt_nonneg _).trans (coefficients.drift_dominates point)
  have hnorm := mul_le_mul_of_nonneg_left
    (data.regularizedGradientNorm_affine_le function coefficients.regularizer constant scalar hscalar point hdiff)
    hdrift
  have hforcing := mul_le_mul_of_nonneg_right hscalar (coefficients.forcing_pos point).le
  unfold SmoothInitialData.regularizedLaplacianSource
  nlinarith

theorem operator_affine_le (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (constant scalar : ℝ) (hscalar : 1 ≤ scalar) (point : M) :
    data.laplacian (fun x => constant + scalar * function x) point +
        data.regularizedLaplacianSource (fun x => constant + scalar * function x)
          coefficients.drift coefficients.regularizer coefficients.forcing point ≤
      scalar * (data.laplacian function point +
        data.regularizedLaplacianSource function coefficients.drift coefficients.regularizer
          coefficients.forcing point) := by
  rw [data.laplacian_affine function hsmooth constant scalar point, mul_add]
  exact add_le_add le_rfl
    (coefficients.source_affine_le function constant scalar hscalar point (hsmooth.mdifferentiableAt (by simp)))

theorem operator_le_at_difference_minimum (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ)
    (hsubsolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ subsolution)
    (hsupersolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ supersolution)
    (point : M) (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hminimum : IsLocalMin (fun point => supersolution point - subsolution point) point) :
    data.laplacian subsolution point +
        data.regularizedLaplacianSource subsolution coefficients.drift coefficients.regularizer
          coefficients.forcing point ≤
      data.laplacian supersolution point +
        data.regularizedLaplacianSource supersolution coefficients.drift coefficients.regularizer
          coefficients.forcing point := by
  have hgradient := data.gradient_eq_zero_at_interior_minimum
    (fun point => supersolution point - subsolution point)
    ((hsupersolution.sub hsubsolution).mdifferentiableAt (by simp)) hinterior hminimum
  have hlaplacian := data.laplacian_nonneg_at_interior_minimum
    (fun point => supersolution point - subsolution point) (hsupersolution.sub hsubsolution)
    hinterior hminimum
  rw [data.laplacian_sub supersolution subsolution hsupersolution hsubsolution point] at hlaplacian
  obtain ⟨vector, _, _, hdifference⟩ :=
    coefficients.regularizedSource_difference supersolution subsolution hsupersolution hsubsolution
  have hsource : data.regularizedLaplacianSource supersolution coefficients.drift coefficients.regularizer
        coefficients.forcing point -
      data.regularizedLaplacianSource subsolution coefficients.drift coefficients.regularizer
        coefficients.forcing point = 0 := by
    rw [hdifference point, hgradient]
    simp
  linarith

theorem comparison_of_strict_supersolution (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ)
    (hsubsolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ subsolution)
    (hsupersolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ supersolution)
    (region : Set M) (hinterior : ∀ point ∈ region, (𝓡∂ 3).IsInteriorPoint point)
    (houtside : ∀ point ∉ region, subsolution point ≤ supersolution point)
    (hlimit : Tendsto (fun point => supersolution point - subsolution point) (cocompact M) (𝓝 0))
    (hsuboperator : ∀ point ∈ region, 0 ≤ data.laplacian subsolution point +
      data.regularizedLaplacianSource subsolution coefficients.drift coefficients.regularizer
        coefficients.forcing point)
    (hsuperoperator : ∀ point ∈ region, data.laplacian supersolution point +
      data.regularizedLaplacianSource supersolution coefficients.drift coefficients.regularizer
        coefficients.forcing point < 0) :
    ∀ point, subsolution point ≤ supersolution point := by
  intro point
  by_contra horder
  have hnegative : supersolution point - subsolution point < 0 := by linarith
  obtain ⟨minimum, hminimum, hvalue⟩ := exists_negative_global_minimum
    (fun point => supersolution point - subsolution point)
    (hsupersolution.continuous.sub hsubsolution.continuous) hlimit point hnegative
  have hregion : minimum ∈ region := by
    by_contra hout
    have := houtside minimum hout
    linarith
  have hminimumLocal := hminimum.isLocalMin (by simp)
  have hcomparison := coefficients.operator_le_at_difference_minimum subsolution supersolution
    hsubsolution hsupersolution minimum (hinterior minimum hregion) hminimumLocal
  have hsub := hsuboperator minimum hregion
  have hsuper := hsuperoperator minimum hregion
  linarith

theorem comparison_on_compact (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ)
    (hsubsolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ subsolution)
    (hsupersolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ supersolution)
    (region : Set M) (hcompact : IsCompact region)
    (hinterior : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point)
    (hboundary : ∀ point ∈ region, point ∉ interior region → subsolution point ≤ supersolution point)
    (hsuboperator : ∀ point ∈ interior region, 0 ≤ data.laplacian subsolution point +
      data.regularizedLaplacianSource subsolution coefficients.drift coefficients.regularizer
        coefficients.forcing point)
    (hsuperoperator : ∀ point ∈ interior region, data.laplacian supersolution point +
      data.regularizedLaplacianSource supersolution coefficients.drift coefficients.regularizer
        coefficients.forcing point < 0) :
    ∀ point ∈ region, subsolution point ≤ supersolution point := by
  intro point hpoint
  by_contra horder
  have hnegative : supersolution point - subsolution point < 0 := by linarith
  obtain ⟨minimum, hminimumRegion, hminimum⟩ := hcompact.exists_isMinOn ⟨point, hpoint⟩
    (hsupersolution.continuous.sub hsubsolution.continuous).continuousOn
  have hvalue : supersolution minimum - subsolution minimum < 0 :=
    (hminimum hpoint).trans_lt hnegative
  have hminimumInterior : minimum ∈ interior region := by
    by_contra hout
    have := hboundary minimum hminimumRegion hout
    linarith
  have hminimumLocal := hminimum.isLocalMin (mem_interior_iff_mem_nhds.mp hminimumInterior)
  have hcomparison := coefficients.operator_le_at_difference_minimum subsolution supersolution
    hsubsolution hsupersolution minimum (hinterior minimum hminimumInterior) hminimumLocal
  have hsub := hsuboperator minimum hminimumInterior
  have hsuper := hsuperoperator minimum hminimumInterior
  linarith

theorem comparison_with_exterior_supersolution (coefficients : ScalarEquationCoefficients endChart data)
    (barrier : M → ℝ) (hbarrier : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier)
    (exponent constant radius : ℝ) (hconstant : 0 < constant) (hradius : endChart.radius ≤ radius)
    (hsupersolution : ∀ point : SpatialPoint, radius < ‖point‖ →
      data.laplacian barrier (endChart.chart.symm point) +
          data.regularizedLaplacianSource barrier coefficients.drift coefficients.regularizer
            coefficients.forcing (endChart.chart.symm point) ≤
        -constant * ‖point‖ ^ (-(3 + exponent)))
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (scalar : ℝ) (hscalar : 1 ≤ scalar)
    (hlimit : Tendsto (fun point => scalar * barrier point - function point) (cocompact M) (𝓝 0))
    (hinside : ∀ point, point ∉ endChart.chart.source ∨ ‖endChart.chart point‖ ≤ radius →
      function point ≤ scalar * barrier point)
    (hsubsolution : ∀ point : SpatialPoint, radius < ‖point‖ →
      0 ≤ data.laplacian function (endChart.chart.symm point) +
        data.regularizedLaplacianSource function coefficients.drift coefficients.regularizer
          coefficients.forcing (endChart.chart.symm point)) :
    ∀ point, function point ≤ scalar * barrier point := by
  let region : Set M := {point | point ∈ endChart.chart.source ∧ radius < ‖endChart.chart point‖}
  apply coefficients.comparison_of_strict_supersolution function (fun point => scalar * barrier point)
    hfunction (contMDiff_const.mul hbarrier) region
  · intro point hpoint
    exact endChart.source_subset_interior hpoint.1
  · intro point hpoint
    apply hinside point
    by_cases hsource : point ∈ endChart.chart.source
    · right
      exact le_of_not_gt (fun hlarge => hpoint ⟨hsource, hlarge⟩)
    · exact Or.inl hsource
  · exact hlimit
  · intro point hpoint
    have hbound := hsubsolution (endChart.chart point) hpoint.2
    simpa only [endChart.chart.left_inv hpoint.1] using hbound
  · intro point hpoint
    have hbound := coefficients.operator_affine_le barrier hbarrier 0 scalar hscalar point
    simp only [zero_add] at hbound
    have hbase := hsupersolution (endChart.chart point) hpoint.2
    rw [endChart.chart.left_inv hpoint.1] at hbase
    have hnorm : 0 < ‖endChart.chart point‖ :=
      (endChart.radius_pos.trans_le hradius).trans hpoint.2
    have hnegative : data.laplacian barrier point +
        data.regularizedLaplacianSource barrier coefficients.drift coefficients.regularizer
          coefficients.forcing point < 0 :=
      lt_of_le_of_lt hbase (mul_neg_of_neg_of_pos (neg_neg_of_pos hconstant)
        (Real.rpow_pos_of_pos hnorm _))
    exact hbound.trans_lt (mul_neg_of_pos_of_neg (zero_lt_one.trans_le hscalar) hnegative)

end ScalarEquationCoefficients

end

end JSPPenrose
