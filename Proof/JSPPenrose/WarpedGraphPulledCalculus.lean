module

public import JSPPenrose.WarpedGraphFrame
public import JSPPenrose.HessianMomentumCommutation

/-!
Metric compatibility and the commutator of the explicit pulled connection.
Both assertions are derived by differentiating its coefficient formulas.
-/

@[expose] public section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

private theorem sum_option (expression : Option SpatialIndex → ℝ) :
    (∑ index, expression index) = expression none + ∑ index, expression (some index) := by
  exact Fintype.sum_option expression

private theorem derivative_add (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hfirst : DifferentiableAt ℝ first point) (hsecond : DifferentiableAt ℝ second point)
    (direction : SpatialIndex) :
    partialDerivative direction (fun other => first other + second other) point =
      partialDerivative direction first point + partialDerivative direction second point := by
  unfold partialDerivative
  rw [fderiv_fun_add hfirst hsecond]
  rfl

private theorem derivative_sum {ι : Type*} [Fintype ι]
    (field : ι → SpatialPoint → ℝ) {point : SpatialPoint}
    (hfield : ∀ index, DifferentiableAt ℝ (field index) point) (direction : SpatialIndex) :
    partialDerivative direction (fun other => ∑ index, field index other) point =
      ∑ index, partialDerivative direction (field index) point := by
  exact partialDerivative_sum Finset.univ (fun index _ => hfield index) direction

private theorem derivative_differentiable (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) (direction : SpatialIndex) :
    DifferentiableAt ℝ (partialDerivative direction scalar) point := by
  exact ((hscalar.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := spatialDirection direction))).differentiableAt one_ne_zero

private theorem second_derivatives_commute (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) (first second : SpatialIndex) :
    partialDerivative first (partialDerivative second scalar) point =
      partialDerivative second (partialDerivative first scalar) point := by
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hscalar,
    Elliptic.secondPartial_eq_fderiv_fderiv hscalar]
  exact hscalar.isSymmSndFDerivAt (by norm_num) _ _

def liftedMetric (base : TensorField) (point : SpatialPoint) :
    Matrix (Option SpatialIndex) (Option SpatialIndex) ℝ :=
  fun row column => match row, column with
    | some row, some column => base point row column
    | none, none => 1
    | _, _ => 0

private theorem liftedPair_eq_matrix (base : TensorField) (point : SpatialPoint)
    (first second : Option SpatialIndex → ℝ) :
    liftedPair base point first second = first ⬝ᵥ (liftedMetric base point *ᵥ second) := by
  simp only [liftedPair, liftedMetric, Matrix.mulVec, dotProduct, sum_option,
    zero_mul, zero_add, add_zero, one_mul, Finset.sum_const_zero]
  ring

theorem pulledConnection_metric_compatibility
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row)) (direction : SpatialIndex) :
    (fun row column => partialDerivative direction (fun other => liftedMetric base other row column) point) =
      (pulledConnection base lapse function point direction)ᵀ * liftedMetric base point +
        liftedMetric base point * pulledConnection base lapse function point direction := by
  have hgradient : base point *ᵥ coordinateGradient base lapse point =
      fun index => partialDerivative index lapse point := by
    change base point *ᵥ ((base point)⁻¹ *ᵥ (fun index => partialDerivative index lapse point)) = _
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit),
      Matrix.one_mulVec]
  ext row column
  cases row with
  | none =>
      cases column with
      | none =>
          simp only [liftedMetric, pulledConnection, partialDerivative_const, Matrix.add_apply,
            Matrix.mul_apply, Matrix.transpose_apply, sum_option, zero_mul, mul_zero,
            Finset.sum_const_zero, add_zero]
      | some column =>
          have hgradientColumn := congrFun hgradient column
          change (∑ output, base point column output * coordinateGradient base lapse point output) =
            partialDerivative column lapse point at hgradientColumn
          simp only [liftedMetric, pulledConnection, partialDerivative_const, Matrix.add_apply,
            Matrix.mul_apply, Matrix.transpose_apply, sum_option, zero_mul, mul_zero,
            Finset.sum_const_zero, add_zero, zero_add, one_mul]
          have hsum : (∑ output, (-partialDerivative direction function point *
              coordinateGradient base lapse point output) * base point output column) =
              -partialDerivative direction function point * partialDerivative column lapse point := by
            rw [← hgradientColumn, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro output _
            rw [congrFun (hsymmetric output column) point]
            ring
          rw [hsum]
          ring
  | some row =>
      cases column with
      | none =>
          have hgradientRow := congrFun hgradient row
          change (∑ output, base point row output * coordinateGradient base lapse point output) =
            partialDerivative row lapse point at hgradientRow
          simp only [liftedMetric, pulledConnection, partialDerivative_const, Matrix.add_apply,
            Matrix.mul_apply, Matrix.transpose_apply, sum_option, mul_zero,
            Finset.sum_const_zero, add_zero, zero_add, mul_one]
          have hsum : (∑ output, base point row output *
              (-partialDerivative direction function point * coordinateGradient base lapse point output)) =
              -partialDerivative direction function point * partialDerivative row lapse point := by
            rw [← hgradientRow, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro output _
            ring
          rw [hsum]
          ring
      | some column =>
          have h := congrArg (fun tensor : CovariantTensor => tensor row column)
            (tensorPartialDerivative_metric_compatibility base hpositive hsymmetric direction)
          simpa only [liftedMetric, pulledConnection, Matrix.add_apply, Matrix.mul_apply,
            Matrix.transpose_apply, sum_option, zero_mul, mul_zero, add_zero, zero_add,
            coordinateConnectionMatrix, tensorPartialDerivative] using h

private theorem derivative_bilinear_pair {ι : Type*} [Fintype ι]
    (matrix : SpatialPoint → Matrix ι ι ℝ) (first second : SpatialPoint → ι → ℝ)
    {point : SpatialPoint}
    (hmatrix : ∀ row column, DifferentiableAt ℝ (fun other => matrix other row column) point)
    (hfirst : ∀ slot, DifferentiableAt ℝ (fun other => first other slot) point)
    (hsecond : ∀ slot, DifferentiableAt ℝ (fun other => second other slot) point)
    (direction : SpatialIndex) :
    partialDerivative direction (fun other => first other ⬝ᵥ (matrix other *ᵥ second other)) point =
      (fun row => partialDerivative direction (fun other => first other row) point) ⬝ᵥ
          (matrix point *ᵥ second point) +
        first point ⬝ᵥ
          ((fun row column => partialDerivative direction (fun other => matrix other row column) point) *ᵥ
            second point) +
        first point ⬝ᵥ
          (matrix point *ᵥ (fun row => partialDerivative direction (fun other => second other row) point)) := by
  have hterm (row column : ι) : DifferentiableAt ℝ
      (fun other => first other row * (matrix other row column * second other column)) point :=
    (hfirst row).mul ((hmatrix row column).mul (hsecond column))
  have hhorizontal : ∀ row, DifferentiableAt ℝ
      (fun other => ∑ column, first other row * (matrix other row column * second other column)) point :=
    fun row => DifferentiableAt.fun_sum (u := Finset.univ) (fun column _ => hterm row column)
  change partialDerivative direction
      (fun other => ∑ row, first other row * (∑ column, matrix other row column * second other column)) point = _
  simp only [Finset.mul_sum]
  rw [derivative_sum _ hhorizontal]
  simp_rw [fun row => derivative_sum _ (hterm row)]
  simp_rw [fun i j => partialDerivative_mul (hfirst i) ((hmatrix i j).fun_mul (hsecond j)),
    fun i j => partialDerivative_mul (hmatrix i j) (hsecond j)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring

theorem liftedPair_derivative
    (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (first second : SpatialPoint → Option SpatialIndex → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfirst : ∀ slot, DifferentiableAt ℝ (fun other => first other slot) point)
    (hsecond : ∀ slot, DifferentiableAt ℝ (fun other => second other slot) point)
    (direction : SpatialIndex) :
    partialDerivative direction (fun other => liftedPair base other (first other) (second other)) point =
      liftedPair base point (pulledDerivative base lapse function first point direction) (second point) +
        liftedPair base point (first point) (pulledDerivative base lapse function second point direction) := by
  have hmetric : ∀ row column, DifferentiableAt ℝ
      (fun other => liftedMetric base other row column) point := by
    intro row column
    cases row <;> cases column
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hbase _) _).differentiableAt one_ne_zero
  simp_rw [liftedPair_eq_matrix]
  rw [derivative_bilinear_pair _ _ _ hmetric hfirst hsecond,
    pulledConnection_metric_compatibility base lapse function hpositive hsymmetric direction]
  have hfirstDefinition : pulledDerivative base lapse function first point direction =
      (fun row => partialDerivative direction (fun other => first other row) point) +
        pulledConnection base lapse function point direction *ᵥ first point := rfl
  have hsecondDefinition : pulledDerivative base lapse function second point direction =
      (fun row => partialDerivative direction (fun other => second other row) point) +
        pulledConnection base lapse function point direction *ᵥ second point := rfl
  have hleft : first point ⬝ᵥ
      (((pulledConnection base lapse function point direction)ᵀ * liftedMetric base point) *ᵥ second point) =
      (pulledConnection base lapse function point direction *ᵥ first point) ⬝ᵥ
        (liftedMetric base point *ᵥ second point) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hright : first point ⬝ᵥ
      ((liftedMetric base point * pulledConnection base lapse function point direction) *ᵥ second point) =
      first point ⬝ᵥ (liftedMetric base point *ᵥ
        (pulledConnection base lapse function point direction *ᵥ second point)) := by
    rw [Matrix.mulVec_mulVec]
  rw [hfirstDefinition, hsecondDefinition]
  simp only [Matrix.add_mulVec, dotProduct_add, add_dotProduct, Matrix.mulVec_add, hleft, hright]
  ring

private theorem matrix_derivative_commutator {ι : Type*} [Fintype ι]
    (connection : SpatialIndex → SpatialPoint → Matrix ι ι ℝ)
    (field : SpatialPoint → ι → ℝ) {point : SpatialPoint}
    (hconnection : ∀ direction row column, DifferentiableAt ℝ
      (fun other => connection direction other row column) point)
    (hfield : ∀ row, ContDiffAt ℝ 2 (fun other => field other row) point)
    (first second : SpatialIndex) (output : ι) :
    let derivative := fun direction other row =>
      partialDerivative direction (fun x => field x row) other +
        ∑ column, connection direction other row column * field other column
    partialDerivative first (fun other => derivative second other output) point +
        (∑ row, connection first point output row * derivative second point row) -
      (partialDerivative second (fun other => derivative first other output) point +
        ∑ row, connection second point output row * derivative first point row) =
      ∑ input,
        (partialDerivative first (fun other => connection second other output input) point -
          partialDerivative second (fun other => connection first other output input) point +
          ∑ middle, (connection first point output middle * connection second point middle input -
            connection second point output middle * connection first point middle input)) * field point input := by
  dsimp only
  have hfieldOne (row : ι) := (hfield row).differentiableAt (by norm_num)
  have hproduct (direction : SpatialIndex) (row column : ι) :=
    (hconnection direction row column).fun_mul (hfieldOne column)
  have hsum (direction : SpatialIndex) (row : ι) : DifferentiableAt ℝ
      (fun other => ∑ column, connection direction other row column * field other column) point :=
    DifferentiableAt.fun_sum (u := Finset.univ) (fun column _ => hproduct direction row column)
  rw [derivative_add _ _ (derivative_differentiable _ (hfield output) second) (hsum second output),
    derivative_add _ _ (derivative_differentiable _ (hfield output) first) (hsum first output),
    derivative_sum _ (hproduct second output), derivative_sum _ (hproduct first output),
    second_derivatives_commute _ (hfield output) first second]
  simp_rw [fun i j k => partialDerivative_mul (hconnection i j k) (hfieldOne k)]
  have hfirstProduct : (∑ row, ∑ input,
      connection first point output row * (connection second point row input * field point input)) =
      ∑ input, (∑ row, connection first point output row * connection second point row input) *
        field point input := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro input _
    apply Finset.sum_congr rfl
    intro row _
    ring
  have hsecondProduct : (∑ row, ∑ input,
      connection second point output row * (connection first point row input * field point input)) =
      ∑ input, (∑ row, connection second point output row * connection first point row input) *
        field point input := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro input _
    apply Finset.sum_congr rfl
    intro row _
    ring
  simp only [mul_add, add_mul, sub_mul, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hfirstProduct hsecondProduct ⊢
  linarith only [hfirstProduct, hsecondProduct]

theorem pulledDerivative_commutator
    (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (field : SpatialPoint → Option SpatialIndex → ℝ) {point : SpatialPoint}
    (hconnection : ∀ direction row column, DifferentiableAt ℝ
      (fun other => pulledConnection base lapse function other direction row column) point)
    (hfield : ∀ row, ContDiffAt ℝ 2 (fun other => field other row) point)
    (first second : SpatialIndex) :
    pulledDerivative base lapse function
        (fun other => pulledDerivative base lapse function field other second) point first -
      pulledDerivative base lapse function
        (fun other => pulledDerivative base lapse function field other first) point second =
      pulledCurvature base lapse function point first second *ᵥ field point := by
  funext output
  have h := matrix_derivative_commutator
    (fun direction other => pulledConnection base lapse function other direction) field
    hconnection hfield first second output
  simpa only [pulledDerivative, pulledCurvature, Matrix.mulVec, dotProduct, Pi.sub_apply,
    Finset.sum_sub_distrib] using h

private theorem pulledConnection_differentiable
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 2 function point) (hpositive : (base point).PosDef)
    (direction : SpatialIndex) (row column : Option SpatialIndex) :
    DifferentiableAt ℝ (fun other => pulledConnection base lapse function other direction row column) point := by
  have hpartial (index : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative index function) point :=
    (hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection index))
  have hlapsePartial (index : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative index lapse) point :=
    (hlapse.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection index))
  have hgradient := contDiffAt_coordinateGradient_order 1 (hbase.of_le (by norm_num))
    hlapse hpositive.det_pos.ne'
  cases row with
  | none =>
      cases column with
      | none => exact differentiableAt_const _
      | some column =>
          exact ((hpartial direction).mul (hlapsePartial column)).differentiableAt one_ne_zero
  | some row =>
      cases column with
      | none =>
          exact ((hpartial direction).neg.mul (contDiffAt_pi.mp hgradient row)).differentiableAt one_ne_zero
      | some column =>
          exact (contDiffAt_coordinateChristoffel_order 1 hbase hpositive.det_pos.ne'
            row direction column).differentiableAt one_ne_zero

theorem pulledDerivative_graphTangent_commutator
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) (hpositive : (base point).PosDef)
    (first second index : SpatialIndex) :
    pulledDerivative base lapse function
        (fun other => pulledDerivative base lapse function
          (fun x => graphTangent lapse function x index) other second) point first -
      pulledDerivative base lapse function
        (fun other => pulledDerivative base lapse function
          (fun x => graphTangent lapse function x index) other first) point second =
      pulledCurvature base lapse function point first second *ᵥ graphTangent lapse function point index := by
  apply pulledDerivative_commutator
  · exact pulledConnection_differentiable base lapse function hbase hlapse
      (hfunction.of_le (by norm_num)) hpositive
  · intro slot
    cases slot with
    | none =>
        exact hlapse.mul ((hfunction.fderiv_right (m := 2) (by norm_num)).clm_apply
          (contDiffAt_const (c := spatialDirection index)))
    | some row => exact contDiffAt_const

end

end JSPPenrose.WarpedGraph
