module

public import JSPPenrose.UniformNondivergenceH2

/-!
Freezing the principal coefficient and subtracting the source value at
the center gives an explicit Dirichlet comparison source. Its L2 bound
uses only coefficient and source oscillation and the Hessian energy.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open EllipticPdes.Sobolev
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

def comparisonSource (coefficient : TensorField) (matrix : CovariantTensor)
    (function source : SpatialPoint → ℝ) (center : SpatialPoint) (point : SpatialPoint) : ℝ :=
  source point - source center +
    ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (coefficient point row column - matrix row column) *
        partialD row (partialD column function) point

theorem frozen_principal_eq_comparisonSource
    (coefficient : TensorField) (matrix : CovariantTensor)
    (function source : SpatialPoint → ℝ) (center point : SpatialPoint)
    (hequation : principalValue coefficient function point = source point) :
    principalValue (fun _ => matrix) function point =
      comparisonSource coefficient matrix function source center point + source center := by
  unfold principalValue at hequation ⊢
  unfold comparisonSource
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

theorem comparisonSource_square_bound
    (coefficient : TensorField) (matrix : CovariantTensor)
    (function source : SpatialPoint → ℝ) (center point : SpatialPoint)
    (coefficientOscillation sourceOscillation : ℝ)
    (hcoefficientOscillation : 0 ≤ coefficientOscillation)
    (hsourceOscillation : 0 ≤ sourceOscillation)
    (hcoefficient : ∀ row column,
      |coefficient point row column - matrix row column| ≤ coefficientOscillation)
    (hsource : |source point - source center| ≤ sourceOscillation) :
    comparisonSource coefficient matrix function source center point ^ 2 ≤
      2 * sourceOscillation ^ 2 +
        18 * coefficientOscillation ^ 2 * hessianSquare function point := by
  have hmatrix := matrix_contraction_sq_le
    (fun row column => coefficient point row column - matrix row column)
    (fun row column => partialD row (partialD column function) point)
    coefficientOscillation hcoefficientOscillation hcoefficient
  have hsourceSquare : (source point - source center) ^ 2 ≤ sourceOscillation ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) hsourceOscillation).mpr hsource
  have hsum := add_sq_le (a := source point - source center)
    (b := matrixContraction (fun row column => coefficient point row column - matrix row column)
      (fun row column => partialD row (partialD column function) point))
  change (source point - source center +
    matrixContraction (fun row column => coefficient point row column - matrix row column)
      (fun row column => partialD row (partialD column function) point)) ^ 2 ≤ _
  change _ ≤ 9 * coefficientOscillation ^ 2 * hessianSquare function point at hmatrix
  nlinarith only [hsum, hmatrix, hsourceSquare]

theorem comparisonSource_integral_bound
    (coefficient : TensorField) (matrix : CovariantTensor)
    (function source : SpatialPoint → ℝ) (center : SpatialPoint)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hmeasurable : MeasurableSet region)
    (hcoefficientContinuous : ContinuousOn coefficient region)
    (hsourceContinuous : ContinuousOn source region)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (coefficientOscillation sourceOscillation : ℝ)
    (hcoefficientOscillation : 0 ≤ coefficientOscillation)
    (hsourceOscillation : 0 ≤ sourceOscillation)
    (hcoefficient : ∀ point ∈ region, ∀ row column,
      |coefficient point row column - matrix row column| ≤ coefficientOscillation)
    (hsource : ∀ point ∈ region, |source point - source center| ≤ sourceOscillation) :
    (∫ point in region, comparisonSource coefficient matrix function source center point ^ 2) ≤
      2 * sourceOscillation ^ 2 * volume.real region +
        18 * coefficientOscillation ^ 2 * (∫ point in region, hessianSquare function point) := by
  have hsecondContinuous (row column : SpatialIndex) :
      ContinuousOn (partialD row (partialD column function)) region := by
    intro point hpoint
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other => fderiv ℝ function other (EuclideanSpace.single column 1)) point
      exact ((hfunction point hpoint).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    have hsecond : ContDiffAt ℝ (⊤ : ℕ∞) (partialD row (partialD column function)) point := by
      change ContDiffAt ℝ (⊤ : ℕ∞)
        (fun other => fderiv ℝ (partialD column function) other
          (EuclideanSpace.single row 1)) point
      exact (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact hsecond.continuousAt.continuousWithinAt
  have hhessianContinuous : ContinuousOn (hessianSquare function) region := by
    apply continuousOn_finsetSum
    intro row _
    apply continuousOn_finsetSum
    intro column _
    exact (hsecondContinuous row column).pow 2
  have hcomparisonContinuous : ContinuousOn
      (comparisonSource coefficient matrix function source center) region := by
    apply (hsourceContinuous.sub continuousOn_const).add
    apply continuousOn_finsetSum
    intro row _
    apply continuousOn_finsetSum
    intro column _
    exact (((tensorEntryMap row column).continuous.comp_continuousOn hcoefficientContinuous).sub
      continuousOn_const).mul (hsecondContinuous row column)
  have hconstantIntegrable : IntegrableOn (fun _ : SpatialPoint => 2 * sourceOscillation ^ 2) region :=
    continuousOn_const.integrableOn_compact hcompact
  have hhessianIntegrable := hhessianContinuous.integrableOn_compact (μ := volume) hcompact
  have hbound := setIntegral_mono_on
    ((hcomparisonContinuous.pow 2).integrableOn_compact hcompact)
    (hconstantIntegrable.add (hhessianIntegrable.const_mul (18 * coefficientOscillation ^ 2)))
    hmeasurable (fun point hpoint => comparisonSource_square_bound coefficient matrix function source center point
      coefficientOscillation sourceOscillation hcoefficientOscillation hsourceOscillation
      (hcoefficient point hpoint) (hsource point hpoint))
  change (∫ point in region, comparisonSource coefficient matrix function source center point ^ 2) ≤
    ∫ point in region,
      ((fun _ : SpatialPoint => 2 * sourceOscillation ^ 2) +
        (fun point : SpatialPoint => 18 * coefficientOscillation ^ 2 * hessianSquare function point) :
        SpatialPoint → ℝ) point at hbound
  rw [integral_add' hconstantIntegrable (hhessianIntegrable.const_mul _),
    setIntegral_const, integral_const_mul, smul_eq_mul] at hbound
  nlinarith only [hbound]

theorem second_partial_sub_at
    {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (row column : SpatialIndex) :
    partialD row (partialD column (fun other => first other - second other)) point =
      partialD row (partialD column first) point - partialD row (partialD column second) point := by
  have hfirstOne : ContDiffAt ℝ 1 first point := hfirst.of_le (by norm_num)
  have hsecondOne : ContDiffAt ℝ 1 second point := hsecond.of_le (by norm_num)
  have hpartial : partialD column (fun other => first other - second other) =ᶠ[𝓝 point]
      (fun other => partialD column first other - partialD column second other) := by
    filter_upwards [hfirstOne.eventually (by norm_num), hsecondOne.eventually (by norm_num)]
      with other hfirstOther hsecondOther
    unfold partialD
    rw [fderiv_fun_sub (hfirstOther.differentiableAt one_ne_zero)
      (hsecondOther.differentiableAt one_ne_zero), ContinuousLinearMap.sub_apply]
  have hfirstPartial : DifferentiableAt ℝ (partialD column first) point :=
    ((hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hsecondPartial : DifferentiableAt ℝ (partialD column second) point :=
    ((hsecond.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  change fderiv ℝ (partialD column (fun other => first other - second other)) point
      (EuclideanSpace.single row 1) =
    fderiv ℝ (partialD column first) point (EuclideanSpace.single row 1) -
      fderiv ℝ (partialD column second) point (EuclideanSpace.single row 1)
  rw [hpartial.fderiv_eq (𝕜 := ℝ), fderiv_fun_sub hfirstPartial hsecondPartial,
    ContinuousLinearMap.sub_apply]

theorem principalValue_sub_at (coefficient : TensorField)
    {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point) :
    principalValue coefficient (fun other => first other - second other) point =
      principalValue coefficient first point - principalValue coefficient second point := by
  simp only [principalValue, second_partial_sub_at hfirst hsecond, mul_sub, Finset.sum_sub_distrib]
  ring

theorem constant_comparison_difference_equation
    (coefficient : TensorField) (matrix : CovariantTensor)
    (function correction source : SpatialPoint → ℝ) (center point : SpatialPoint)
    (hfunction : ContDiffAt ℝ 2 function point) (hcorrection : ContDiffAt ℝ 2 correction point)
    (hequation : principalValue coefficient function point = source point)
    (hcomparison : principalValue (fun _ => matrix) correction point =
      comparisonSource coefficient matrix function source center point) :
    principalValue (fun _ => matrix) (fun other => function other - correction other) point = source center := by
  rw [principalValue_sub_at _ hfunction hcorrection,
    frozen_principal_eq_comparisonSource coefficient matrix function source center point hequation,
    hcomparison]
  ring

end

end JSPPenrose.CompactFlatHessian
