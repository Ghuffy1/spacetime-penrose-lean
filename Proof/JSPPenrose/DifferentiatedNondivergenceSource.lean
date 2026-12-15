module

public import JSPPenrose.CompactNondivergenceCalculus
public import JSPPenrose.ScalarSourceH1

/-!
Differentiating the actual nondivergence scalar equation retains its
transport term. The resulting source has a square bound in the Hessian,
gradient, and a constant, using only first derivatives of coefficients.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter
open scoped Topology ContDiff BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

def differentiatedSource (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source : SpatialPoint → ℝ) (direction : SpatialIndex) (point : SpatialPoint) : ℝ :=
  partialD direction source point +
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      partialD direction (fun other => coefficient other row column) point *
        partialD row (partialD column function) point) -
    fderiv ℝ function point (fderiv ℝ drift point (spatialDirection direction))

theorem matrix_norm_le_operator_norm (matrix : CovariantTensor) :
    ‖matrix‖ ≤ ‖Elliptic.matrixCLM matrix‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro row column
  have hentry : Elliptic.matrixCLM matrix (spatialDirection column) row = matrix row column := by
    simp [Elliptic.matrixCLM_apply, spatialDirection, Pi.single_apply]
  rw [← hentry]
  apply (PiLp.norm_apply_le _ row).trans
  simpa [spatialDirection] using (Elliptic.matrixCLM matrix).le_opNorm (spatialDirection column)

theorem matrix_fderiv_norm_le_operator_fderiv_norm
    {coefficient : TensorField} {point : SpatialPoint}
    (hcoefficient : DifferentiableAt ℝ coefficient point) :
    ‖fderiv ℝ coefficient point‖ ≤
      ‖fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point‖ := by
  let matrixMap := RegularizedNorm.matrixOperatorMap
  have hderivative : fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point =
      matrixMap.comp (fderiv ℝ coefficient point) := by
    change fderiv ℝ (matrixMap ∘ coefficient) point = _
    rw [fderiv_comp point matrixMap.differentiableAt hcoefficient, matrixMap.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound (fderiv ℝ coefficient point)
    (M := ‖fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point‖)
    (norm_nonneg (fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point))
  intro vector
  apply (matrix_norm_le_operator_norm (fderiv ℝ coefficient point vector)).trans
  have hvalue : Elliptic.matrixCLM (fderiv ℝ coefficient point vector) =
      fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point vector := by
    have hcoercion :
        (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv
            (fderiv ℝ coefficient point vector) =
          Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)
            (fderiv ℝ coefficient point vector) :=
      congrFun (StarAlgEquiv.coe_toAlgEquiv
        (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)))
        (fderiv ℝ coefficient point vector)
    have hmap : matrixMap (fderiv ℝ coefficient point vector) =
        Elliptic.matrixCLM (fderiv ℝ coefficient point vector) := by
      simpa only [matrixMap, RegularizedNorm.matrixOperatorMap,
        LinearMap.coe_toContinuousLinearMap', AlgEquiv.toLinearMap_apply,
        Elliptic.matrixCLM] using hcoercion
    calc
      _ = matrixMap (fderiv ℝ coefficient point vector) := hmap.symm
      _ = _ := by
        simpa only [ContinuousLinearMap.comp_apply] using
          (congrArg (fun derivative : SpatialPoint →L[ℝ] (SpatialPoint →L[ℝ] SpatialPoint) =>
            derivative vector) hderivative).symm
  rw [hvalue]
  exact (fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point).le_opNorm vector

theorem partialD_drift_term {function : SpatialPoint → ℝ} {drift : SpatialPoint → SpatialPoint}
    {point : SpatialPoint} (hfunction : ContDiffAt ℝ 2 function point)
    (hdrift : DifferentiableAt ℝ drift point) (direction : SpatialIndex) :
    partialD direction (fun other => fderiv ℝ function other (drift other)) point =
      fderiv ℝ (partialD direction function) point (drift point) +
        fderiv ℝ function point (fderiv ℝ drift point (spatialDirection direction)) := by
  have hsecond := (hfunction.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := hfunction.isSymmSndFDerivAt (by norm_num)
    (spatialDirection direction) (drift point)
  unfold partialD
  rw [fderiv_clm_apply hsecond hdrift, fderiv_clm_apply hsecond (differentiableAt_const _)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]
  simp only [spatialDirection] at hsymm ⊢
  rw [hsymm]
  ring

theorem differentiated_nondivergence_equation
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source : SpatialPoint → ℝ) {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hdrift : ContDiffAt ℝ 1 drift point) (hfunction : ContDiffAt ℝ 3 function point)
    (hequation : (fun other => Elliptic.nondivOperator
      (fun x => Elliptic.matrixCLM (coefficient x)) drift (fun _ => 0) function other)
        =ᶠ[𝓝 point] source) (direction : SpatialIndex) :
    Elliptic.nondivOperator (fun other => Elliptic.matrixCLM (coefficient other))
      drift (fun _ => 0) (partialD direction function) point =
        differentiatedSource coefficient drift function source direction point := by
  have htwo : ContDiffAt ℝ 2 function point := hfunction.of_le (by norm_num)
  have hq : ContDiffAt ℝ 2 (partialD direction function) point :=
    (hfunction.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hprincipalEquation : (fun other => principalValue coefficient function other +
      fderiv ℝ function other (drift other)) =ᶠ[𝓝 point] source := by
    filter_upwards [hequation, htwo.eventually (by norm_num)] with other hother hsmooth
    rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace hsmooth,
      zero_mul, add_zero] at hother
    exact hother
  have hderivative := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    hprincipalEquation.fderiv_eq
  have hprincipalSmooth : ContDiffAt ℝ 1 (principalValue coefficient function) point := by
    have hfirst (column : SpatialIndex) : ContDiffAt ℝ 2 (partialD column function) point :=
      (hfunction.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have hsecond (row column : SpatialIndex) : ContDiffAt ℝ 1
        (partialD row (partialD column function)) point :=
      ((hfirst column).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    unfold principalValue
    apply ContDiffAt.neg
    apply ContDiffAt.sum
    intro row _
    apply ContDiffAt.sum
    intro column _
    exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hcoefficient).mul
      (hsecond row column)
  have hdriftTerm : DifferentiableAt ℝ (fun other => fderiv ℝ function other (drift other)) point :=
    ((htwo.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (hdrift.differentiableAt one_ne_zero)
  rw [fderiv_fun_add (hprincipalSmooth.differentiableAt one_ne_zero) hdriftTerm,
    ContinuousLinearMap.add_apply] at hderivative
  change partialD direction (principalValue coefficient function) point +
      partialD direction (fun other => fderiv ℝ function other (drift other)) point =
    partialD direction source point at hderivative
  rw [principalValue_derivative coefficient function hcoefficient hfunction direction,
    partialD_drift_term htwo (hdrift.differentiableAt one_ne_zero) direction] at hderivative
  rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace hq, zero_mul, add_zero]
  unfold differentiatedSource
  linarith only [hderivative]

theorem coefficient_derivative_contraction_square_bound
    {coefficient : TensorField} {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcoefficient : DifferentiableAt ℝ coefficient point) (bound : ℝ) (hbound : 0 ≤ bound)
    (hderivative : ‖fderiv ℝ coefficient point‖ ≤ bound) (direction : SpatialIndex) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      partialD direction (fun other => coefficient other row column) point *
        partialD row (partialD column function) point) ^ 2 ≤
      9 * bound ^ 2 * hessianSquare function point := by
  exact matrix_contraction_sq_le
    (fun row column => partialD direction (fun other => coefficient other row column) point)
    (fun row column => partialD row (partialD column function) point) bound hbound
    (fun row column => (norm_partialDerivative_tensorEntry_le hcoefficient direction row column).trans hderivative)

theorem derivative_drift_pairing_square_bound
    (function : SpatialPoint → ℝ) (drift : SpatialPoint → SpatialPoint) (point : SpatialPoint)
    (bound : ℝ) (hbound : 0 ≤ bound) (hdrift : ‖fderiv ℝ drift point‖ ≤ bound)
    (direction : SpatialIndex) :
    (fderiv ℝ function point (fderiv ℝ drift point (spatialDirection direction))) ^ 2 ≤
      bound ^ 2 * ‖gradient function point‖ ^ 2 := by
  have haxis : ‖fderiv ℝ drift point (spatialDirection direction)‖ ≤ bound := by
    apply ((fderiv ℝ drift point).le_opNorm (spatialDirection direction)).trans
    simpa [spatialDirection] using hdrift
  have hpairing : |fderiv ℝ function point (fderiv ℝ drift point (spatialDirection direction))| ≤
      ‖gradient function point‖ * bound := by
    rw [← inner_gradient_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left haxis (norm_nonneg _))
  have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hbound)).mpr hpairing
  simpa only [sq_abs, mul_pow, mul_comm] using h

theorem differentiatedSource_square_bound
    {coefficient : TensorField} {drift : SpatialPoint → SpatialPoint}
    {function source : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcoefficient : DifferentiableAt ℝ coefficient point)
    (bound sourceHessian sourceGradient sourceConstant : ℝ)
    (hbound : 0 ≤ bound)
    (hcoefficientBound : ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hdriftBound : ‖fderiv ℝ drift point‖ ≤ bound)
    (direction : SpatialIndex)
    (hsource : (partialD direction source point) ^ 2 ≤
      sourceHessian * hessianSquare function point +
        sourceGradient * ‖gradient function point‖ ^ 2 + sourceConstant) :
    (differentiatedSource coefficient drift function source direction point) ^ 2 ≤
      (4 * sourceHessian + 36 * bound ^ 2) * hessianSquare function point +
        (4 * sourceGradient + 4 * bound ^ 2) * ‖gradient function point‖ ^ 2 +
          4 * sourceConstant := by
  have hfirst := coefficient_derivative_contraction_square_bound (function := function)
    hcoefficient bound hbound hcoefficientBound direction
  have hsecond := derivative_drift_pairing_square_bound function drift point bound hbound hdriftBound direction
  let correction := ∑ row : SpatialIndex, ∑ column : SpatialIndex,
    partialD direction (fun other => coefficient other row column) point *
      partialD row (partialD column function) point
  let transport := fderiv ℝ function point (fderiv ℝ drift point (spatialDirection direction))
  have hsum : (partialD direction source point + correction - transport) ^ 2 ≤
      4 * (partialD direction source point) ^ 2 + 4 * correction ^ 2 + 4 * transport ^ 2 := by
    nlinarith [sq_nonneg (partialD direction source point - correction),
      sq_nonneg (partialD direction source point + correction + transport), sq_nonneg transport]
  unfold differentiatedSource
  change (partialD direction source point + correction - transport) ^ 2 ≤ _
  change correction ^ 2 ≤ _ at hfirst
  change transport ^ 2 ≤ _ at hsecond
  nlinarith only [hsum, hsource, hfirst, hsecond]

theorem differentiated_regularized_source_square_bound
    {coefficient : TensorField} {drift : SpatialPoint → SpatialPoint}
    {weight regularizer forcing function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hweight : ContDiffAt ℝ 1 weight point) (hregularizer : ContDiffAt ℝ 1 regularizer point)
    (hforcing : ContDiffAt ℝ 1 forcing point) (hfunction : ContDiffAt ℝ 2 function point)
    (ellipticity bound : ℝ) (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hregularizerNonzero : regularizer point ≠ 0)
    (hcoercive : ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hcoefficientBound : ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hdriftBound : ‖fderiv ℝ drift point‖ ≤ bound)
    (hweightBound : |weight point| ≤ bound) (hweightDerivativeBound : ‖fderiv ℝ weight point‖ ≤ bound)
    (hregularizerBound : |regularizer point| ≤ bound)
    (hregularizerDerivativeBound : ‖fderiv ℝ regularizer point‖ ≤ bound)
    (hforcingDerivativeBound : ‖fderiv ℝ forcing point‖ ≤ bound) (direction : SpatialIndex) :
    (differentiatedSource coefficient drift function
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1)
        direction point) ^ 2 ≤
      (144 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 + 36 * bound ^ 2) * hessianSquare function point +
      (16 * (‖RegularizedNorm.matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
        bound * Real.sqrt bound) ^ 2 + 4 * bound ^ 2) * ‖gradient function point‖ ^ 2 +
      16 * (2 * bound ^ 2 + bound) ^ 2 := by
  have hsource := RegularizedNorm.weightedCoordinateSource_partial_square_bound
    hcoefficient hweight hregularizer hforcing hfunction ellipticity bound 1
    hellipticity hbound (by norm_num) (by simpa only [one_mul] using hregularizerNonzero)
    hcoercive hoperatorBound hcoefficientBound hweightBound hweightDerivativeBound
    hregularizerBound hregularizerDerivativeBound hforcingDerivativeBound direction
  have h := differentiatedSource_square_bound (hcoefficient.differentiableAt one_ne_zero)
    bound (36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2)
    (4 * (‖RegularizedNorm.matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
      bound * Real.sqrt bound) ^ 2) (4 * (2 * bound ^ 2 + bound) ^ 2)
    hbound hcoefficientBound hdriftBound direction hsource
  convert h using 1 <;> ring

end

end JSPPenrose.CompactFlatHessian
