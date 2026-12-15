module

public import JSPPenrose.CompactFlatHessianEstimate
public import JSPPenrose.EllipticCoordinateOperator
public import JSPPenrose.CompactDivergence

/-!
Local product and differentiation identities for the nondivergence
principal operator. Coefficient derivatives appear only when the equation
is differentiated or converted to divergence form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem cutoff_product_smooth {function cutoff : SpatialPoint → ℝ}
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff,
      ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContDiff ℝ (⊤ : ℕ∞) (fun point => cutoff point * function point) := by
  apply contDiff_iff_contDiffAt.mpr
  intro point
  by_cases hpoint : point ∈ tsupport cutoff
  · exact hcutoff.contDiffAt.mul (hfunction point hpoint)
  · have hzero : cutoff =ᶠ[𝓝 point] (0 : SpatialPoint → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hpoint
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with other hother
    simp only [hother, Pi.zero_apply, zero_mul]

theorem principalValue_eq_negative_trace {coefficient : TensorField}
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) :
    principalValue coefficient function point =
      -Elliptic.traceHessian (Elliptic.matrixCLM (coefficient point)) function point := by
  rw [Elliptic.traceHessian_matrixCLM]
  simp only [principalValue, ← Elliptic.secondPartial_eq_fderiv_fderiv hfunction,
    ← partialD_eq_partialDerivative]

theorem principalValue_eq_source_sub_drift
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source : SpatialPoint → ℝ) {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point)
    (hequation : Elliptic.nondivOperator
      (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        function point = source point) :
    principalValue coefficient function point = source point - fderiv ℝ function point (drift point) := by
  rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace hfunction,
    zero_mul, add_zero] at hequation
  linarith

theorem partialD_product_at {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point)
    (index : SpatialIndex) :
    partialD index (fun other => first other * second other) point =
      partialD index first point * second point + first point * partialD index second point :=
  partialDerivative_mul hfirst hsecond index

theorem second_partial_product_at {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (row column : SpatialIndex) :
    partialD row (partialD column (fun other => first other * second other)) point =
      partialD row (partialD column first) point * second point +
        partialD column first point * partialD row second point +
        partialD row first point * partialD column second point +
        first point * partialD row (partialD column second) point := by
  have hfirstOne : ContDiffAt ℝ 1 first point := hfirst.of_le (by norm_num)
  have hsecondOne : ContDiffAt ℝ 1 second point := hsecond.of_le (by norm_num)
  have hfirstPartial : ContDiffAt ℝ 1 (partialD column first) point :=
    (hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hsecondPartial : ContDiffAt ℝ 1 (partialD column second) point :=
    (hsecond.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hproduct : partialD column (fun other => first other * second other) =ᶠ[𝓝 point]
      (fun other => partialD column first other * second other +
        first other * partialD column second other) := by
    filter_upwards [hfirstOne.eventually (by norm_num), hsecondOne.eventually (by norm_num)]
      with other hfirstOther hsecondOther
    exact partialD_product_at (hfirstOther.differentiableAt one_ne_zero)
      (hsecondOther.differentiableAt one_ne_zero) column
  have hsumDerivative : HasFDerivAt
      (fun other => partialD column first other * second other +
        first other * partialD column second other)
      ((partialD column first point • fderiv ℝ second point +
          second point • fderiv ℝ (partialD column first) point) +
        (first point • fderiv ℝ (partialD column second) point +
          partialD column second point • fderiv ℝ first point)) point :=
    (((hfirstPartial.differentiableAt one_ne_zero).hasFDerivAt.mul
      (hsecondOne.differentiableAt one_ne_zero).hasFDerivAt).add
      ((hfirstOne.differentiableAt one_ne_zero).hasFDerivAt.mul
        (hsecondPartial.differentiableAt one_ne_zero).hasFDerivAt))
  change fderiv ℝ (partialD column (fun other => first other * second other)) point
      (EuclideanSpace.single row 1) = _
  rw [hproduct.fderiv_eq, hsumDerivative.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, partialD]
  ring

def cutoffCommutator (coefficient : TensorField)
    (cutoff function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  -∑ row : SpatialIndex, ∑ column : SpatialIndex,
    coefficient point row column *
      (partialD row (partialD column cutoff) point * function point +
        partialD column cutoff point * partialD row function point +
        partialD row cutoff point * partialD column function point)

theorem principalValue_cutoff_product {coefficient : TensorField}
    {cutoff function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcutoff : ContDiffAt ℝ 2 cutoff point) (hfunction : ContDiffAt ℝ 2 function point) :
    principalValue coefficient (fun other => cutoff other * function other) point =
      cutoff point * principalValue coefficient function point +
        cutoffCommutator coefficient cutoff function point := by
  have hterm (row column : SpatialIndex) :
      coefficient point row column *
        partialD row (partialD column (fun other => cutoff other * function other)) point =
      cutoff point * (coefficient point row column * partialD row (partialD column function) point) +
        coefficient point row column *
          (partialD row (partialD column cutoff) point * function point +
            partialD column cutoff point * partialD row function point +
            partialD row cutoff point * partialD column function point) := by
    rw [second_partial_product_at hcutoff hfunction]
    ring
  unfold principalValue cutoffCommutator
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem principalValue_derivative
    (coefficient : TensorField) (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hfunction : ContDiffAt ℝ 3 function point) (direction : SpatialIndex) :
    partialD direction (principalValue coefficient function) point =
      principalValue coefficient (partialD direction function) point -
        ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          partialD direction (fun other => coefficient other row column) point *
            partialD row (partialD column function) point := by
  have hentry (row column : SpatialIndex) : DifferentiableAt ℝ
      (fun other => coefficient other row column) point :=
    ((tensorEntryMap row column).contDiff.contDiffAt.comp point hcoefficient).differentiableAt one_ne_zero
  have hfirst (column : SpatialIndex) : ContDiffAt ℝ 2 (partialD column function) point :=
    (hfunction.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hsecond (row column : SpatialIndex) :
      ContDiffAt ℝ 1 (partialD row (partialD column function)) point :=
    ((hfirst column).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hthird (row column : SpatialIndex) :
      partialD direction (partialD row (partialD column function)) point =
        partialD row (partialD column (partialD direction function)) point := by
    have hswap : partialD direction (partialD column function) =ᶠ[𝓝 point]
        partialD column (partialD direction function) := by
      filter_upwards [(hfunction.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).eventually (by norm_num)]
        with other hother
      exact partialD_commute_at hother direction column
    rw [partialD_commute_at (hfirst column) direction row]
    change fderiv ℝ (partialD direction (partialD column function)) point
      (spatialDirection row) = _
    rw [hswap.fderiv_eq]
    rfl
  unfold principalValue
  change partialDerivative direction (fun other =>
    -(∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coefficient other row column * partialD row (partialD column function) other)) point = _
  rw [partialDerivative_neg]
  rw [partialDerivative_sum
    (f := fun row other => ∑ column : SpatialIndex,
      coefficient other row column * partialD row (partialD column function) other)
    Finset.univ (fun row _ =>
      DifferentiableAt.fun_sum (u := Finset.univ) (fun column _ =>
        (hentry row column).mul ((hsecond row column).differentiableAt one_ne_zero))) direction]
  simp_rw [partialDerivative_sum
    (f := fun column other => coefficient other _ column * partialD _ (partialD column function) other)
    Finset.univ (fun column _ =>
      (hentry _ column).mul ((hsecond _ column).differentiableAt one_ne_zero)) direction]
  have hterm (row column : SpatialIndex) :
      partialDerivative direction
        (fun other => coefficient other row column * partialD row (partialD column function) other) point =
      partialD direction (fun other => coefficient other row column) point *
          partialD row (partialD column function) point +
        coefficient point row column * partialD row (partialD column (partialD direction function)) point := by
    have hproduct := partialDerivative_mul (hentry row column)
      ((hsecond row column).differentiableAt one_ne_zero) direction
    change partialDerivative direction
        (fun other => coefficient other row column * partialD row (partialD column function) other) point =
      partialDerivative direction (fun other => coefficient other row column) point *
          partialD row (partialD column function) point +
        coefficient point row column * partialDerivative direction (partialD row (partialD column function)) point
      at hproduct
    simpa only [← partialD_eq_partialDerivative, hthird row column] using hproduct
  have hterms := congrArg Neg.neg (Finset.sum_congr (s₁ := (Finset.univ : Finset SpatialIndex)) rfl
    (fun row _ => Finset.sum_congr (s₁ := (Finset.univ : Finset SpatialIndex)) rfl
      (fun column _ => hterm row column)))
  exact hterms.trans (by simp only [Finset.sum_add_distrib]; ring)

def coordinateFlux (coefficient : TensorField) (function : SpatialPoint → ℝ)
    (point : SpatialPoint) : CartesianPoint :=
  fun row => ∑ column : SpatialIndex,
    coefficient point row column * partialD column function point

def divergenceSource (coefficient : TensorField)
    (drift : SpatialPoint → SpatialPoint) (function source : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  source point - fderiv ℝ function point (drift point) -
    ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      partialD row (fun other => coefficient other row column) point *
        partialD column function point

theorem coordinateFlux_contDiffAt_one {coefficient : TensorField}
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hfunction : ContDiffAt ℝ 2 function point) :
    ContDiffAt ℝ 1 (coordinateFlux coefficient function) point := by
  apply contDiffAt_pi.mpr
  intro row
  apply ContDiffAt.sum
  intro column _
  exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hcoefficient).mul
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

theorem coordinateFlux_divergence {coefficient : TensorField}
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hfunction : ContDiffAt ℝ 2 function point) :
    spatialDivergence (coordinateFlux coefficient function) point =
      -principalValue coefficient function point +
        ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          partialD row (fun other => coefficient other row column) point *
            partialD column function point := by
  have hentry (row column : SpatialIndex) : DifferentiableAt ℝ
      (fun other => coefficient other row column) point :=
    ((tensorEntryMap row column).contDiff.contDiffAt.comp point hcoefficient).differentiableAt one_ne_zero
  have hfirst (column : SpatialIndex) : DifferentiableAt ℝ (partialD column function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  rw [spatialDivergence_eq_sum_partial
    ((coordinateFlux_contDiffAt_one hcoefficient hfunction).differentiableAt one_ne_zero)]
  have hrow (row : SpatialIndex) :
      partialDerivative row (fun other => coordinateFlux coefficient function other row) point =
        ∑ column : SpatialIndex,
          (partialD row (fun other => coefficient other row column) point *
              partialD column function point +
            coefficient point row column * partialD row (partialD column function) point) := by
    change partialDerivative row (fun other => ∑ column : SpatialIndex,
      coefficient other row column * partialD column function other) point = _
    rw [partialDerivative_sum
      (f := fun column other => coefficient other row column * partialD column function other)
      Finset.univ (fun column _ => (hentry row column).mul (hfirst column)) row]
    apply Finset.sum_congr rfl
    intro column _
    exact partialD_product_at (hentry row column) (hfirst column) row
  simp_rw [hrow, Finset.sum_add_distrib]
  unfold principalValue
  ring

theorem coordinateFlux_divergence_of_nondivergence
    {coefficient : TensorField} {drift : SpatialPoint → SpatialPoint}
    {function source : SpatialPoint → ℝ} {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hfunction : ContDiffAt ℝ 2 function point)
    (hequation : Elliptic.nondivOperator
      (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        function point = source point) :
    spatialDivergence (coordinateFlux coefficient function) point =
      -divergenceSource coefficient drift function source point := by
  rw [coordinateFlux_divergence hcoefficient hfunction,
    principalValue_eq_source_sub_drift coefficient drift function source hfunction hequation]
  unfold divergenceSource
  ring

theorem fderiv_matrix_flux (coefficient : TensorField)
    (test function : SpatialPoint → ℝ) (point : SpatialPoint) :
    fderiv ℝ test point (Elliptic.matrixCLM (coefficient point) (gradient function point)) =
      ∑ row : SpatialIndex, partialDerivative row test point *
        coordinateFlux coefficient function point row := by
  rw [Elliptic.fderiv_eq_sum_partial]
  apply Finset.sum_congr rfl
  intro row _
  rw [Elliptic.matrixCLM_apply]
  simp only [coordinateFlux, gradient_coordinate_apply, ← partialD_eq_partialDerivative]
  ring

theorem integral_test_of_nondivergence
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hcoefficient : ∀ point ∈ tsupport test, ContDiffAt ℝ 1 coefficient point)
    (hfunction : ∀ point ∈ tsupport test, ContDiffAt ℝ 2 function point)
    (hequation : ∀ point ∈ tsupport test, Elliptic.nondivOperator
      (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        function point = source point) :
    (∫ point, fderiv ℝ test point
      (Elliptic.matrixCLM (coefficient point) (gradient function point)) -
        test point * divergenceSource coefficient drift function source point) = 0 := by
  have hidentity := integral_spatial_integrationByParts_of_support htest
    (fun point hpoint => coordinateFlux_contDiffAt_one (hcoefficient point hpoint)
      (hfunction point hpoint)) hsupport
  convert hidentity using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change fderiv ℝ test point (Elliptic.matrixCLM (coefficient point) (gradient function point)) -
        test point * divergenceSource coefficient drift function source point =
      (∑ i, partialDerivative i test point * coordinateFlux coefficient function point i) +
        test point * spatialDivergence (coordinateFlux coefficient function) point
    rw [fderiv_matrix_flux]
    by_cases hpoint : point ∈ tsupport test
    · rw [coordinateFlux_divergence_of_nondivergence (hcoefficient point hpoint)
        (hfunction point hpoint) (hequation point hpoint)]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint]
      ring

end

end JSPPenrose.CompactFlatHessian
