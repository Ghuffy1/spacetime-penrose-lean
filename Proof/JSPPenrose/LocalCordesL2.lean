module

public import JSPPenrose.CompactCordesL2
public import JSPPenrose.UniformCutoffHessian
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
The compact-support Cordes estimate is applied to the actual cutoff product.
Its source, value, and gradient terms use the existing product calculation.
No coefficient derivative or entrywise smallness assumption is required.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem local_hessian_energy_of_frobenius_defect
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (cutoff function source : SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hsupport : HasCompactSupport cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) volume)
    (hsource : ContinuousOn source (tsupport cutoff))
    (inner : Set SpatialPoint) (hinner : MeasurableSet inner)
    (hone : ∀ point ∈ inner, cutoff =ᶠ[𝓝 point] (fun _ => 1))
    (matrixBound cutoffBound cutoffFirst cutoffSecond driftBound : ℝ)
    (hmatrix : 0 ≤ matrixBound) (hcutoffBound : 0 ≤ cutoffBound)
    (hfirst : 0 ≤ cutoffFirst) (hsecond : 0 ≤ cutoffSecond) (hdriftBound : 0 ≤ driftBound)
    (defect : ℝ) (hdefectNonnegative : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hclose : ∀ point ∈ tsupport cutoff,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2)
    (hentries : ∀ point ∈ tsupport cutoff, ∀ row column,
      |coefficient point row column| ≤ matrixBound)
    (hcutoffValue : ∀ point, |cutoff point| ≤ cutoffBound)
    (hcutoffFirst : ∀ point, ∀ row, |partialD row cutoff point| ≤ cutoffFirst)
    (hcutoffSecond : ∀ point, ∀ row column,
      |partialD row (partialD column cutoff) point| ≤ cutoffSecond)
    (hdrift : ∀ point ∈ tsupport cutoff, ‖drift point‖ ≤ driftBound)
    (hequation : ∀ point ∈ tsupport cutoff, Elliptic.nondivOperator
      (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        function point = source point) :
    (1 - defect) ^ 2 * (∫ point in inner, hessianSquare function point) ≤
      4 * cutoffBound ^ 2 * (∫ point in tsupport cutoff, source point ^ 2) +
        (4 * cutoffBound ^ 2 * driftBound ^ 2 +
          1296 * matrixBound ^ 2 * cutoffFirst ^ 2) *
            (∫ point in tsupport cutoff, ‖gradient function point‖ ^ 2) +
        324 * matrixBound ^ 2 * cutoffSecond ^ 2 *
          (∫ point in tsupport cutoff, function point ^ 2) := by
  let localized := fun point => cutoff point * function point
  have hlocalized : ContDiff ℝ (⊤ : ℕ∞) localized := cutoff_product_smooth hcutoff hfunction
  have hlocalizedSupport : HasCompactSupport localized := hsupport.mul_right
  have hsupportSubset : tsupport localized ⊆ tsupport cutoff := by
    apply closure_mono
    intro point hpoint
    by_contra hzero
    exact hpoint (by simp only [localized, not_ne_iff.mp hzero, zero_mul])
  have hlocalizedBound := compact_hessian_energy_le_of_frobenius_defect coefficient localized
    hlocalized hlocalizedSupport hcoefficient defect hdefectNonnegative hdefectSmall
    (fun point hpoint => hclose point (hsupportSubset hpoint))
  have hinnerEqual : (∫ point in inner, hessianSquare function point) =
      ∫ point in inner, hessianSquare localized point := by
    apply setIntegral_congr_fun hinner
    intro point hpoint
    apply hessianSquare_congr_germ
    symm
    filter_upwards [hone point hpoint] with other hother
    simp only [localized, hother, one_mul]
  have hinnerLe : (∫ point in inner, hessianSquare function point) ≤
      ∫ point, hessianSquare localized point := by
    rw [hinnerEqual]
    exact setIntegral_le_integral (hessianSquare_integrable hlocalized hlocalizedSupport)
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hprincipalZero (point : SpatialPoint) (hpoint : point ∉ tsupport cutoff) :
      (principalValue coefficient localized point) ^ 2 = 0 := by
    have hsecondZero (row column : SpatialIndex) :
        partialD row (partialD column localized) point = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hpoint (hsupportSubset
        (tsupport_partialD_subset column localized
          (tsupport_partialD_subset row (partialD column localized) h)))
    simp only [principalValue, hsecondZero, mul_zero, Finset.sum_const_zero,
      neg_zero, zero_pow two_ne_zero]
  have hfunctionContinuous : ContinuousOn function (tsupport cutoff) :=
    fun point hpoint => (hfunction point hpoint).continuousAt.continuousWithinAt
  have hgradientContinuous : ContinuousOn (gradient function) (tsupport cutoff) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      ((hfunction point hpoint).of_le (by simp))).continuousAt.continuousWithinAt
  have hsourceSquare := (hsource.pow 2).integrableOn_compact (μ := volume) hsupport
  have hfunctionSquare := (hfunctionContinuous.pow 2).integrableOn_compact (μ := volume) hsupport
  have hgradientSquare := (hgradientContinuous.norm.pow 2).integrableOn_compact (μ := volume) hsupport
  change Integrable (fun point => source point ^ 2) (volume.restrict (tsupport cutoff)) at hsourceSquare
  change Integrable (fun point => function point ^ 2) (volume.restrict (tsupport cutoff)) at hfunctionSquare
  change Integrable (fun point => ‖gradient function point‖ ^ 2)
    (volume.restrict (tsupport cutoff)) at hgradientSquare
  have hprincipalMeasurable : AEStronglyMeasurable
      (fun point => (principalValue coefficient localized point) ^ 2) volume := by
    have hsecond (row column : SpatialIndex) :
        Continuous (partialD row (partialD column localized)) :=
      (contDiff_partialD (contDiff_partialD hlocalized column) row).continuous
    have hvalue : AEStronglyMeasurable (principalValue coefficient localized) volume := by
      unfold principalValue
      exact (Finset.univ.aestronglyMeasurable_fun_sum fun row _ =>
        Finset.univ.aestronglyMeasurable_fun_sum fun column _ =>
          (hcoefficient row column).mul (hsecond row column).aestronglyMeasurable).neg
    exact hvalue.pow 2
  have hpointwise (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) :
      (principalValue coefficient localized point) ^ 2 ≤
        4 * cutoffBound ^ 2 * source point ^ 2 +
          (4 * cutoffBound ^ 2 * driftBound ^ 2 +
            1296 * matrixBound ^ 2 * cutoffFirst ^ 2) * ‖gradient function point‖ ^ 2 +
          324 * matrixBound ^ 2 * cutoffSecond ^ 2 * function point ^ 2 :=
    cutoff_principal_sq_bound coefficient drift cutoff function source
      ((hfunction point hpoint).of_le (by simp)) (hcutoff.contDiffAt.of_le (by simp))
      matrixBound cutoffBound cutoffFirst cutoffSecond driftBound
      hmatrix hcutoffBound hfirst hsecond hdriftBound
      (hentries point hpoint) (hcutoffValue point) (hcutoffFirst point) (hcutoffSecond point)
      (hdrift point hpoint) (hequation point hpoint)
  have hprincipalOn : IntegrableOn
      (fun point => (principalValue coefficient localized point) ^ 2) (tsupport cutoff) := by
    apply (((hsourceSquare.const_mul (4 * cutoffBound ^ 2)).add
      (hgradientSquare.const_mul (4 * cutoffBound ^ 2 * driftBound ^ 2 +
        1296 * matrixBound ^ 2 * cutoffFirst ^ 2))).add
      (hfunctionSquare.const_mul (324 * matrixBound ^ 2 * cutoffSecond ^ 2))).mono'
        (hprincipalMeasurable.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (isClosed_tsupport cutoff).measurableSet] with point hpoint
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (principalValue coefficient localized point)), Pi.add_apply] using hpointwise point hpoint
  have hprincipal : Integrable (fun point => (principalValue coefficient localized point) ^ 2) :=
    hprincipalOn.integrable_of_forall_notMem_eq_zero hprincipalZero
  have hprincipalBound : (∫ point, (principalValue coefficient localized point) ^ 2) ≤
      4 * cutoffBound ^ 2 * (∫ point in tsupport cutoff, source point ^ 2) +
        (4 * cutoffBound ^ 2 * driftBound ^ 2 +
          1296 * matrixBound ^ 2 * cutoffFirst ^ 2) *
            (∫ point in tsupport cutoff, ‖gradient function point‖ ^ 2) +
        324 * matrixBound ^ 2 * cutoffSecond ^ 2 *
          (∫ point in tsupport cutoff, function point ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hprincipalZero]
    have hpointwise := setIntegral_mono_on hprincipal.integrableOn
      (((hsourceSquare.const_mul (4 * cutoffBound ^ 2)).add
        (hgradientSquare.const_mul (4 * cutoffBound ^ 2 * driftBound ^ 2 +
          1296 * matrixBound ^ 2 * cutoffFirst ^ 2))).add
        (hfunctionSquare.const_mul (324 * matrixBound ^ 2 * cutoffSecond ^ 2)))
      (isClosed_tsupport cutoff).measurableSet hpointwise
    change (∫ point in tsupport cutoff, (principalValue coefficient localized point) ^ 2) ≤
      ∫ point in tsupport cutoff,
        (((fun point : SpatialPoint => 4 * cutoffBound ^ 2 * source point ^ 2) +
          (fun point : SpatialPoint => (4 * cutoffBound ^ 2 * driftBound ^ 2 +
            1296 * matrixBound ^ 2 * cutoffFirst ^ 2) * ‖gradient function point‖ ^ 2)) +
          (fun point : SpatialPoint => 324 * matrixBound ^ 2 * cutoffSecond ^ 2 *
            function point ^ 2) : SpatialPoint → ℝ) point at hpointwise
    rw [integral_add' ((hsourceSquare.const_mul _).add (hgradientSquare.const_mul _))
      (hfunctionSquare.const_mul _),
      integral_add' (hsourceSquare.const_mul _) (hgradientSquare.const_mul _)] at hpointwise
    simpa only [integral_const_mul] using hpointwise
  exact (mul_le_mul_of_nonneg_left hinnerLe (sq_nonneg (1 - defect))).trans
    (hlocalizedBound.trans hprincipalBound)


private theorem second_partial_sub_affine
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ) (row column : SpatialIndex) :
    partialD row (partialD column (fun other => function other - (linear other + constant))) point =
      partialD row (partialD column function) point := by
  have hpartial : partialD column
      (fun other => function other - (linear other + constant)) =ᶠ[𝓝 point]
      (fun other => partialD column function other - linear (spatialDirection column)) := by
    filter_upwards [(hfunction.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)]
      with other hother
    have haffine : HasFDerivAt (fun value : SpatialPoint => linear value + constant) linear other :=
      linear.hasFDerivAt.add_const constant
    have hderivative := (hother.differentiableAt one_ne_zero).hasFDerivAt.sub haffine
    change fderiv ℝ (fun value => function value - (linear value + constant)) other
      (spatialDirection column) = _
    change (fderiv ℝ (function - (fun value => linear value + constant)) other) _ = _
    rw [hderivative.fderiv, sub_apply]
    rfl
  change fderiv ℝ
    (partialD column (fun other => function other - (linear other + constant))) point
      (spatialDirection row) = _
  rw [hpartial.fderiv_eq, fderiv_sub_const]
  rfl

theorem local_affine_residual_hessian_energy
    (coefficient : TensorField) (cutoff function source : SpatialPoint → ℝ)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hsupport : HasCompactSupport cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) volume)
    (hsource : ContinuousOn source (tsupport cutoff))
    (inner : Set SpatialPoint) (hinner : MeasurableSet inner)
    (hinnerSubset : inner ⊆ tsupport cutoff)
    (hone : ∀ point ∈ inner, cutoff =ᶠ[𝓝 point] (fun _ => 1))
    (matrixBound cutoffBound cutoffFirst cutoffSecond : ℝ)
    (hmatrix : 0 ≤ matrixBound) (hcutoffBound : 0 ≤ cutoffBound)
    (hfirst : 0 ≤ cutoffFirst) (hsecond : 0 ≤ cutoffSecond)
    (defect : ℝ) (hdefectNonnegative : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hclose : ∀ point ∈ tsupport cutoff,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2)
    (hentries : ∀ point ∈ tsupport cutoff, ∀ row column,
      |coefficient point row column| ≤ matrixBound)
    (hcutoffValue : ∀ point, |cutoff point| ≤ cutoffBound)
    (hcutoffFirst : ∀ point, ∀ row, |partialD row cutoff point| ≤ cutoffFirst)
    (hcutoffSecond : ∀ point, ∀ row column,
      |partialD row (partialD column cutoff) point| ≤ cutoffSecond)
    (hequation : ∀ point ∈ tsupport cutoff,
      principalValue coefficient function point = source point) :
    (1 - defect) ^ 2 * (∫ point in inner, hessianSquare function point) ≤
      4 * cutoffBound ^ 2 * (∫ point in tsupport cutoff, source point ^ 2) +
        1296 * matrixBound ^ 2 * cutoffFirst ^ 2 *
          (∫ point in tsupport cutoff,
            ‖gradient (fun other => function other - (linear other + constant)) point‖ ^ 2) +
        324 * matrixBound ^ 2 * cutoffSecond ^ 2 *
          (∫ point in tsupport cutoff, (function point - (linear point + constant)) ^ 2) := by
  let residual := fun point => function point - (linear point + constant)
  have hresidual : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ (⊤ : ℕ∞) residual point :=
    fun point hpoint => (hfunction point hpoint).sub
      (linear.contDiff.contDiffAt.add contDiffAt_const)
  have hsecondResidual (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff)
      (row column : SpatialIndex) :
      partialD row (partialD column residual) point = partialD row (partialD column function) point :=
    second_partial_sub_affine ((hfunction point hpoint).of_le (by simp)) linear constant row column
  have hresidualEquation (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) :
      Elliptic.nondivOperator (fun other => Elliptic.matrixCLM (coefficient other))
        (fun _ => 0) (fun _ => 0) residual point = source point := by
    rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace
      ((hresidual point hpoint).of_le (by simp))]
    simp only [map_zero, zero_mul, add_zero]
    have hprincipal : principalValue coefficient residual point =
        principalValue coefficient function point := by
      simp only [principalValue, hsecondResidual point hpoint]
    exact hprincipal.trans (hequation point hpoint)
  have henergy := local_hessian_energy_of_frobenius_defect coefficient (fun _ => 0)
    cutoff residual source hcutoff hsupport hresidual hcoefficient hsource inner hinner hone
    matrixBound cutoffBound cutoffFirst cutoffSecond 0
    hmatrix hcutoffBound hfirst hsecond le_rfl defect hdefectNonnegative hdefectSmall
    hclose hentries hcutoffValue hcutoffFirst hcutoffSecond (by simp) hresidualEquation
  have hinnerHessian : (∫ point in inner, hessianSquare residual point) =
      ∫ point in inner, hessianSquare function point := by
    apply setIntegral_congr_fun hinner
    intro point hpoint
    simp only [hessianSquare, hsecondResidual point (hinnerSubset hpoint)]
  rw [hinnerHessian] at henergy
  simpa only [zero_pow two_ne_zero, mul_zero, zero_add, residual] using henergy

end

end JSPPenrose.CompactFlatHessian
