module

public import JSPPenrose.UniformNondivergenceEnergy

/-!
The compact flat estimate localizes with a fixed cutoff. Its numerical
right-hand side involves the source, scalar and gradient energies only.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem cutoffCommutator_sq_bound (coefficient : TensorField)
    (cutoff function : SpatialPoint → ℝ) (point : SpatialPoint)
    (matrixBound cutoffFirst cutoffSecond : ℝ)
    (hmatrix : 0 ≤ matrixBound) (hfirst : 0 ≤ cutoffFirst) (hsecond : 0 ≤ cutoffSecond)
    (hentries : ∀ row column, |coefficient point row column| ≤ matrixBound)
    (hcutoffFirst : ∀ row, |partialD row cutoff point| ≤ cutoffFirst)
    (hcutoffSecond : ∀ row column, |partialD row (partialD column cutoff) point| ≤ cutoffSecond) :
    (cutoffCommutator coefficient cutoff function point) ^ 2 ≤
      162 * matrixBound ^ 2 * cutoffSecond ^ 2 * function point ^ 2 +
        648 * matrixBound ^ 2 * cutoffFirst ^ 2 * ‖gradient function point‖ ^ 2 := by
  have hrow (row column : SpatialIndex) :
      |coefficient point row column *
        (partialD row (partialD column cutoff) point * function point +
          partialD column cutoff point * partialD row function point +
          partialD row cutoff point * partialD column function point)| ≤
        matrixBound * (cutoffSecond * |function point| +
          2 * cutoffFirst * ‖gradient function point‖) := by
    rw [abs_mul]
    apply mul_le_mul (hentries row column) _ (abs_nonneg _) hmatrix
    calc
      _ ≤ |partialD row (partialD column cutoff) point * function point| +
          |partialD column cutoff point * partialD row function point| +
          |partialD row cutoff point * partialD column function point| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ cutoffSecond * |function point| +
          cutoffFirst * ‖gradient function point‖ + cutoffFirst * ‖gradient function point‖ := by
        simp only [abs_mul]
        exact add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right (hcutoffSecond row column) (abs_nonneg _))
            (mul_le_mul (hcutoffFirst column) (abs_partialD_le_norm_gradient function point row)
              (abs_nonneg _) hfirst))
          (mul_le_mul (hcutoffFirst row) (abs_partialD_le_norm_gradient function point column)
            (abs_nonneg _) hfirst)
      _ = _ := by ring
  have hcommutator : |cutoffCommutator coefficient cutoff function point| ≤
      9 * matrixBound * (cutoffSecond * |function point| +
        2 * cutoffFirst * ‖gradient function point‖) := by
    unfold cutoffCommutator
    rw [abs_neg]
    calc
      _ ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          |coefficient point row column *
            (partialD row (partialD column cutoff) point * function point +
              partialD column cutoff point * partialD row function point +
              partialD row cutoff point * partialD column function point)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun row _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex,
          matrixBound * (cutoffSecond * |function point| +
            2 * cutoffFirst * ‖gradient function point‖) :=
        Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hrow row column
      _ = _ := by simp; ring
  have hnonnegative : 0 ≤ 9 * matrixBound * (cutoffSecond * |function point| +
      2 * cutoffFirst * ‖gradient function point‖) := by positivity
  have hsquare := (sq_le_sq₀ (abs_nonneg _) hnonnegative).mpr hcommutator
  rw [sq_abs] at hsquare
  have htwo := add_sq_le (a := cutoffSecond * |function point|)
    (b := 2 * cutoffFirst * ‖gradient function point‖)
  have hweighted := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (9 * matrixBound) ^ 2)
  calc
    _ ≤ (9 * matrixBound) ^ 2 *
        (cutoffSecond * |function point| + 2 * cutoffFirst * ‖gradient function point‖) ^ 2 := by
      simpa only [mul_pow] using hsquare
    _ ≤ (9 * matrixBound) ^ 2 *
        (2 * ((cutoffSecond * |function point|) ^ 2 +
          (2 * cutoffFirst * ‖gradient function point‖) ^ 2)) := hweighted
    _ = _ := by simp only [mul_pow, sq_abs]; ring

theorem cutoff_principal_sq_bound (coefficient : TensorField)
    (drift : SpatialPoint → SpatialPoint) (cutoff function source : SpatialPoint → ℝ)
    {point : SpatialPoint} (hfunction : ContDiffAt ℝ 2 function point)
    (hcutoff : ContDiffAt ℝ 2 cutoff point)
    (matrixBound cutoffBound cutoffFirst cutoffSecond driftBound : ℝ)
    (hmatrix : 0 ≤ matrixBound) (hcutoffBound : 0 ≤ cutoffBound)
    (hfirst : 0 ≤ cutoffFirst) (hsecond : 0 ≤ cutoffSecond) (hdriftBound : 0 ≤ driftBound)
    (hentries : ∀ row column, |coefficient point row column| ≤ matrixBound)
    (hcutoffValue : |cutoff point| ≤ cutoffBound)
    (hcutoffFirst : ∀ row, |partialD row cutoff point| ≤ cutoffFirst)
    (hcutoffSecond : ∀ row column, |partialD row (partialD column cutoff) point| ≤ cutoffSecond)
    (hdrift : ‖drift point‖ ≤ driftBound)
    (hequation : Elliptic.nondivOperator
      (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        function point = source point) :
    (principalValue coefficient (fun other => cutoff other * function other) point) ^ 2 ≤
      4 * cutoffBound ^ 2 * source point ^ 2 +
        (4 * cutoffBound ^ 2 * driftBound ^ 2 +
          1296 * matrixBound ^ 2 * cutoffFirst ^ 2) * ‖gradient function point‖ ^ 2 +
        324 * matrixBound ^ 2 * cutoffSecond ^ 2 * function point ^ 2 := by
  have hcommutator := cutoffCommutator_sq_bound coefficient cutoff function point
    matrixBound cutoffFirst cutoffSecond hmatrix hfirst hsecond hentries hcutoffFirst hcutoffSecond
  have hcutoffSquare : cutoff point ^ 2 ≤ cutoffBound ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hcutoffBound).mpr hcutoffValue
  have hdriftValue : |fderiv ℝ function point (drift point)| ≤
      driftBound * ‖gradient function point‖ := by
    calc
      _ ≤ ‖fderiv ℝ function point‖ * ‖drift point‖ := by
        simpa only [Real.norm_eq_abs] using (fderiv ℝ function point).le_opNorm (drift point)
      _ ≤ ‖fderiv ℝ function point‖ * driftBound :=
        mul_le_mul_of_nonneg_left hdrift (norm_nonneg _)
      _ = _ := by rw [norm_fderiv_eq_norm_gradient]; ring
  have hdriftSquare : (fderiv ℝ function point (drift point)) ^ 2 ≤
      driftBound ^ 2 * ‖gradient function point‖ ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdriftValue
    simpa only [sq_abs, mul_pow] using h
  rw [principalValue_cutoff_product hcutoff hfunction,
    principalValue_eq_source_sub_drift coefficient drift function source hfunction hequation]
  have hfirstSplit := add_sq_le (a := cutoff point *
    (source point - fderiv ℝ function point (drift point)))
    (b := cutoffCommutator coefficient cutoff function point)
  have hsecondSplit : (source point - fderiv ℝ function point (drift point)) ^ 2 ≤
      2 * (source point ^ 2 + (fderiv ℝ function point (drift point)) ^ 2) := by
    nlinarith [sq_nonneg (source point + fderiv ℝ function point (drift point))]
  have hweightedSplit := mul_le_mul_of_nonneg_left hsecondSplit (sq_nonneg (cutoff point))
  have hsourceCutoff := mul_le_mul_of_nonneg_right hcutoffSquare (sq_nonneg (source point))
  have hdriftCutoff := mul_le_mul_of_nonneg_right hcutoffSquare
    (sq_nonneg (fderiv ℝ function point (drift point)))
  have hdriftWeighted := mul_le_mul_of_nonneg_left hdriftSquare (sq_nonneg cutoffBound)
  nlinarith only [hfirstSplit, hweightedSplit, hsourceCutoff, hdriftCutoff, hdriftWeighted, hcommutator]

theorem hessianSquare_congr_germ {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) :
    hessianSquare first point = hessianSquare second point := by
  have hfirst (column : SpatialIndex) : partialD column first =ᶠ[𝓝 point] partialD column second := by
    filter_upwards [hequal.fderiv (𝕜 := ℝ)] with other hderivative
    change fderiv ℝ first other (EuclideanSpace.single column 1) =
      fderiv ℝ second other (EuclideanSpace.single column 1)
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
      derivative (EuclideanSpace.single column 1)) hderivative
  have hsecond (row column : SpatialIndex) :
      partialD row (partialD column first) point = partialD row (partialD column second) point := by
    change fderiv ℝ (partialD column first) point (EuclideanSpace.single row 1) =
      fderiv ℝ (partialD column second) point (EuclideanSpace.single row 1)
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
      derivative (EuclideanSpace.single row 1)) ((hfirst column).fderiv_eq (𝕜 := ℝ))
  simp only [hessianSquare, hsecond]

theorem hessianSquare_integrable {function : SpatialPoint → ℝ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function) (hsupport : HasCompactSupport function) :
    Integrable (hessianSquare function) := by
  apply integrable_finsetSum
  intro row _
  apply integrable_finsetSum
  intro column _
  have hcontinuous := (contDiff_partialD (contDiff_partialD hsmooth column) row).continuous
  have hcompact := hasCompactSupport_partialD (hasCompactSupport_partialD hsupport column) row
  have hproduct := (hcontinuous.mul hcontinuous).integrable_of_hasCompactSupport
    (μ := volume) hcompact.mul_right
  change Integrable (fun point => partialD row (partialD column function) point *
    partialD row (partialD column function) point) volume at hproduct
  simpa only [pow_two] using hproduct

theorem principalValue_square_integrable (coefficient : TensorField)
    {function : SpatialPoint → ℝ} (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (hsupport : HasCompactSupport function)
    (hcoefficient : ContinuousOn coefficient (tsupport function)) :
    Integrable (fun point => (principalValue coefficient function point) ^ 2) := by
  have hcontinuous : ContinuousOn (principalValue coefficient function) (tsupport function) := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro row _
    apply continuousOn_finsetSum
    intro column _
    exact ((tensorEntryMap row column).continuous.comp_continuousOn hcoefficient).mul
      (contDiff_partialD (contDiff_partialD hsmooth column) row).continuous.continuousOn
  apply integrable_of_tsupport_subset_compact _ (tsupport function) hsupport (hcontinuous.pow 2)
  intro point hpoint
  by_contra houtside
  have hsecond (row column : SpatialIndex) : partialD row (partialD column function) point = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      houtside (tsupport_partialD_subset column function
        (tsupport_partialD_subset row (partialD column function) h))
  change (principalValue coefficient function point) ^ 2 ≠ 0 at hpoint
  exact hpoint (by simp only [principalValue, hsecond, mul_zero,
    Finset.sum_const_zero, neg_zero, zero_pow two_ne_zero])

theorem local_hessian_energy_bound
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (cutoff function source : SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hsupport : HasCompactSupport cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (hcoefficient : ContinuousOn coefficient (tsupport cutoff))
    (hsource : ContinuousOn source (tsupport cutoff))
    (inner : Set SpatialPoint) (hinner : MeasurableSet inner)
    (hone : ∀ point ∈ inner, cutoff =ᶠ[𝓝 point] (fun _ => 1))
    (matrixBound cutoffBound cutoffFirst cutoffSecond driftBound : ℝ)
    (hmatrix : 0 ≤ matrixBound) (hcutoffBound : 0 ≤ cutoffBound)
    (hfirst : 0 ≤ cutoffFirst) (hsecond : 0 ≤ cutoffSecond) (hdriftBound : 0 ≤ driftBound)
    (hclose : ∀ point ∈ tsupport cutoff, ∀ row column,
      |coefficient point row column - (1 : CovariantTensor) row column| ≤ 1 / 6)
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
    (∫ point in inner, hessianSquare function point) ≤
      16 * cutoffBound ^ 2 * (∫ point in tsupport cutoff, source point ^ 2) +
        (16 * cutoffBound ^ 2 * driftBound ^ 2 +
          5184 * matrixBound ^ 2 * cutoffFirst ^ 2) *
            (∫ point in tsupport cutoff, ‖gradient function point‖ ^ 2) +
        1296 * matrixBound ^ 2 * cutoffSecond ^ 2 *
          (∫ point in tsupport cutoff, function point ^ 2) := by
  let localized := fun point => cutoff point * function point
  have hlocalized : ContDiff ℝ (⊤ : ℕ∞) localized := cutoff_product_smooth hcutoff hfunction
  have hlocalizedSupport : HasCompactSupport localized := hsupport.mul_right
  have hsupportSubset : tsupport localized ⊆ tsupport cutoff := by
    apply closure_mono
    intro point hpoint
    by_contra hzero
    exact hpoint (by simp only [localized, not_ne_iff.mp hzero, zero_mul])
  have hlocalizedCoefficient : ContinuousOn coefficient (tsupport localized) :=
    hcoefficient.mono hsupportSubset
  have hlocalizedBound := hessian_energy_le_four_principal_energy coefficient localized
    hlocalized hlocalizedSupport hlocalizedCoefficient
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
  have hprincipal := principalValue_square_integrable coefficient hlocalized hlocalizedSupport
    hlocalizedCoefficient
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
      (isClosed_tsupport cutoff).measurableSet (fun point hpoint =>
        cutoff_principal_sq_bound coefficient drift cutoff function source
          ((hfunction point hpoint).of_le (by simp)) (hcutoff.contDiffAt.of_le (by simp))
          matrixBound cutoffBound cutoffFirst cutoffSecond driftBound
          hmatrix hcutoffBound hfirst hsecond hdriftBound
          (hentries point hpoint) (hcutoffValue point) (hcutoffFirst point) (hcutoffSecond point)
          (hdrift point hpoint) (hequation point hpoint))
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
  have hfour := mul_le_mul_of_nonneg_left hprincipalBound (by norm_num : (0 : ℝ) ≤ 4)
  linarith [hinnerLe.trans hlocalizedBound]

end

end JSPPenrose.CompactFlatHessian
