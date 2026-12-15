module

public import JSPPenrose.CompactNondivergenceCalculus
public import JSPPenrose.ScalarLocalH1Bound

/-!
An explicit initial gradient-energy estimate for nondivergence equations.
All quantities on the right depend on the cutoff, value bound and uniform
coefficient data supplied before a particular scalar function is chosen.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem norm_fderiv_eq_norm_gradient (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    ‖fderiv ℝ function point‖ = ‖gradient function point‖ := by
  exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map
    (fderiv ℝ function point)).symm

theorem abs_partialD_le_norm_gradient (function : SpatialPoint → ℝ)
    (point : SpatialPoint) (index : SpatialIndex) :
    |partialD index function point| ≤ ‖gradient function point‖ := by
  change |partialDerivative index function point| ≤ ‖gradient function point‖
  rw [← gradient_coordinate_apply]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient function point) index

theorem divergenceSource_growth (coefficient : TensorField)
    (drift : SpatialPoint → SpatialPoint) (function source : SpatialPoint → ℝ)
    {point : SpatialPoint} (hcoefficient : DifferentiableAt ℝ coefficient point)
    (coefficientDerivative driftBound sourceDrift sourceConstant : ℝ)
    (hcoefficientDerivative : ‖fderiv ℝ coefficient point‖ ≤ coefficientDerivative)
    (hdrift : ‖drift point‖ ≤ driftBound)
    (hsource : |source point| ≤ sourceDrift * ‖gradient function point‖ + sourceConstant) :
    |divergenceSource coefficient drift function source point| ≤
      (sourceDrift + driftBound + 9 * coefficientDerivative) * ‖gradient function point‖ +
        sourceConstant := by
  have hderivative : |fderiv ℝ function point (drift point)| ≤
      driftBound * ‖gradient function point‖ := by
    calc
      _ ≤ ‖fderiv ℝ function point‖ * ‖drift point‖ := by
        simpa only [Real.norm_eq_abs] using
          (fderiv ℝ function point).le_opNorm (drift point)
      _ ≤ ‖fderiv ℝ function point‖ * driftBound :=
        mul_le_mul_of_nonneg_left hdrift (norm_nonneg _)
      _ = _ := by rw [norm_fderiv_eq_norm_gradient]; ring
  have hentry (row column : SpatialIndex) :
      |partialD row (fun other => coefficient other row column) point| ≤ coefficientDerivative := by
    have hpartial : |partialD row (fun other => coefficient other row column) point| ≤
        ‖fderiv ℝ coefficient point‖ := by
      have h := norm_partialDerivative_tensorEntry_le hcoefficient row row column
      change ‖partialD row (fun other => coefficient other row column) point‖ ≤
        ‖fderiv ℝ coefficient point‖ at h
      simpa only [Real.norm_eq_abs] using h
    exact hpartial.trans hcoefficientDerivative
  have hsum : |∑ row : SpatialIndex, ∑ column : SpatialIndex,
      partialD row (fun other => coefficient other row column) point *
        partialD column function point| ≤
      9 * coefficientDerivative * ‖gradient function point‖ := by
    calc
      _ ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          |partialD row (fun other => coefficient other row column) point *
            partialD column function point| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun row _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex,
          coefficientDerivative * ‖gradient function point‖ := by
        apply Finset.sum_le_sum
        intro row _
        apply Finset.sum_le_sum
        intro column _
        rw [abs_mul]
        exact mul_le_mul (hentry row column) (abs_partialD_le_norm_gradient function point column)
          (abs_nonneg _) ((norm_nonneg _).trans hcoefficientDerivative)
      _ = _ := by simp; ring
  unfold divergenceSource
  calc
    _ ≤ |source point - fderiv ℝ function point (drift point)| +
        |∑ row : SpatialIndex, ∑ column : SpatialIndex,
          partialD row (fun other => coefficient other row column) point *
            partialD column function point| := abs_sub _ _
    _ ≤ (|source point| + |fderiv ℝ function point (drift point)|) +
        |∑ row : SpatialIndex, ∑ column : SpatialIndex,
          partialD row (fun other => coefficient other row column) point *
            partialD column function point| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := by nlinarith only [hsource, hderivative, hsum]

theorem divergenceSource_continuousOn
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hcoefficient : ∀ point ∈ region, ContDiffAt ℝ 1 coefficient point)
    (hdrift : ContinuousOn drift region)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ 2 function point)
    (hsource : ContinuousOn source region) :
    ContinuousOn (divergenceSource coefficient drift function source) region := by
  have hgradient : ContinuousOn (fderiv ℝ function) region :=
    fun point hpoint => ((hfunction point hpoint).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hentry (row column : SpatialIndex) : ContinuousOn
      (partialD row (fun other => coefficient other row column)) region := by
    intro point hpoint
    exact ((((tensorEntryMap row column).contDiff.contDiffAt.comp point
      (hcoefficient point hpoint)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hpartial (column : SpatialIndex) : ContinuousOn (partialD column function) region :=
    hgradient.clm_apply continuousOn_const
  exact (hsource.sub (hgradient.clm_apply hdrift)).sub
    (continuousOn_finsetSum Finset.univ fun row _ => continuousOn_finsetSum Finset.univ fun column _ =>
      (hentry row column).mul (hpartial column))

theorem cutoff_gradient_energy_of_nondivergence
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source cutoff : SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hsupport : HasCompactSupport cutoff)
    (hcoefficient : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ 1 coefficient point)
    (hdrift : ContinuousOn drift (tsupport cutoff))
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ 2 function point)
    (hsource : ContinuousOn source (tsupport cutoff))
    (ellipticity fluxBound coefficientDerivative driftBound sourceDrift sourceConstant valueBound : ℝ)
    (hellipticity : 0 < ellipticity) (hsourceConstant : 0 ≤ sourceConstant) (hvalueBound : 0 ≤ valueBound)
    (hcoercive : ∀ point ∈ tsupport cutoff, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hflux : ∀ point ∈ tsupport cutoff, ‖Elliptic.matrixCLM (coefficient point)‖ ≤ fluxBound)
    (hcoefficientDerivative : ∀ point ∈ tsupport cutoff,
      ‖fderiv ℝ coefficient point‖ ≤ coefficientDerivative)
    (hdriftBound : ∀ point ∈ tsupport cutoff, ‖drift point‖ ≤ driftBound)
    (hsourceBound : ∀ point ∈ tsupport cutoff,
      |source point| ≤ sourceDrift * ‖gradient function point‖ + sourceConstant)
    (hvalue : ∀ point ∈ tsupport cutoff, |function point| ≤ valueBound)
    (hequation : ∀ point ∈ tsupport cutoff, Elliptic.nondivOperator
      (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        function point = source point) :
    (∫ point, cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
      (((sourceDrift + driftBound + 9 * coefficientDerivative) ^ 2 / ellipticity + 1 / 2) *
          valueBound ^ 2 * (∫ point, cutoff point ^ 2) +
        (4 * fluxBound ^ 2 / ellipticity) * valueBound ^ 2 *
          (∫ point, ‖gradient cutoff point‖ ^ 2) +
        (sourceConstant ^ 2 / 2) * (∫ point, cutoff point ^ 2)) / (ellipticity / 2) := by
  let test := fun point => cutoff point ^ 2 * function point
  have htest : ContDiff ℝ 1 test := by
    apply contDiff_iff_contDiffAt.mpr
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · have hcutoffTwo : ContDiffAt ℝ 2 cutoff point := hcutoff.contDiffAt.of_le (by simp)
      exact ((hcutoffTwo.pow 2).mul (hfunction point hpoint)).of_le (by norm_num)
    · have hzero : cutoff =ᶠ[𝓝 point] (0 : SpatialPoint → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hpoint
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      simp only [test, hother, Pi.zero_apply, zero_pow two_ne_zero, zero_mul]
  have htestSubset : tsupport test ⊆ tsupport cutoff := by
    apply closure_mono
    intro point hpoint
    by_contra hzero
    have hzero' : cutoff point = 0 := not_ne_iff.mp hzero
    exact hpoint (by simp only [test, hzero', zero_pow two_ne_zero, zero_mul])
  have htestSupport : HasCompactSupport test :=
    hsupport.of_isClosed_subset (isClosed_tsupport test) htestSubset
  have hidentity := integral_test_of_nondivergence coefficient drift function source test
    htest htestSupport (fun point hpoint => hcoefficient point (htestSubset hpoint))
    (fun point hpoint => hfunction point (htestSubset hpoint))
    (fun point hpoint => hequation point (htestSubset hpoint))
  have hmatrix : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point))
      (tsupport cutoff) :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hpoint => (hcoefficient point hpoint).continuousAt.continuousWithinAt)
  have henergy := smooth_cutoff_energy_of_divergence_identity
    (fun point => Elliptic.matrixCLM (coefficient point)) function
    (divergenceSource coefficient drift function source) cutoff hfunction
    (hcutoff.of_le (by simp)) hsupport hmatrix
    (divergenceSource_continuousOn coefficient drift function source (tsupport cutoff)
      hcoefficient hdrift hfunction hsource)
    hellipticity (sourceDrift + driftBound + 9 * coefficientDerivative) fluxBound sourceConstant
    hsourceConstant hcoercive hflux
    (fun point hpoint => divergenceSource_growth coefficient drift function source
      ((hcoefficient point hpoint).differentiableAt one_ne_zero)
      coefficientDerivative driftBound sourceDrift sourceConstant
      (hcoefficientDerivative point hpoint) (hdriftBound point hpoint) (hsourceBound point hpoint))
    hidentity
  have hcontinuous : ContinuousOn function (tsupport cutoff) :=
    fun point hpoint => (hfunction point hpoint).continuousAt.continuousWithinAt
  have hcutoffWeightSupport : Function.support (fun point => cutoff point ^ 2) ⊆ tsupport cutoff := by
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside, zero_pow two_ne_zero])
  have hgradientContinuous : Continuous (gradient cutoff) := by
    change Continuous (fun point =>
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ cutoff point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      (hcutoff.continuous_fderiv (by simp))
  have hgradientWeightSupport : Function.support (fun point => ‖gradient cutoff point‖ ^ 2) ⊆
      tsupport cutoff := by
    intro point hpoint
    by_contra houtside
    have hzero : gradient cutoff point = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ houtside, map_zero]
    exact hpoint (by simp only [hzero, norm_zero, zero_pow two_ne_zero])
  obtain ⟨_, _, hvalueIntegral⟩ := integral_weighted_square_le_of_abs_le
    (fun point => cutoff point ^ 2) function (tsupport cutoff) hsupport
    (hcutoff.continuous.pow 2).continuousOn hcutoffWeightSupport
    (fun point _ => sq_nonneg _) hcontinuous valueBound hvalueBound hvalue
  obtain ⟨_, _, hgradientIntegral⟩ := integral_weighted_square_le_of_abs_le
    (fun point => ‖gradient cutoff point‖ ^ 2) function (tsupport cutoff) hsupport
    (hgradientContinuous.norm.pow 2).continuousOn hgradientWeightSupport
    (fun point _ => sq_nonneg _) hcontinuous valueBound hvalueBound hvalue
  have hgradientIntegral' : (∫ point, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) ≤
      valueBound ^ 2 * (∫ point, ‖gradient cutoff point‖ ^ 2) := by
    simpa only [mul_comm] using hgradientIntegral
  apply (le_div_iff₀' (by positivity : 0 < ellipticity / 2)).mpr
  have hvalueCoefficient : 0 ≤
      (sourceDrift + driftBound + 9 * coefficientDerivative) ^ 2 / ellipticity + 1 / 2 := by
    positivity
  have hcutoffCoefficient : 0 ≤ 4 * fluxBound ^ 2 / ellipticity := by positivity
  have hbound := add_le_add_right
    (add_le_add (mul_le_mul_of_nonneg_left hvalueIntegral hvalueCoefficient)
      (mul_le_mul_of_nonneg_left hgradientIntegral' hcutoffCoefficient))
    ((sourceConstant ^ 2 / 2) * (∫ point, cutoff point ^ 2))
  exact henergy.trans (by nlinarith only [hbound])

end

end JSPPenrose.CompactFlatHessian
