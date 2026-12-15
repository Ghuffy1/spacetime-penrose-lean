module

public import JSPPenrose.CoordinateLaplacian
public import JSPPenrose.EllipticCoordinateOperator
public import JSPPenrose.InverseMetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
The variable-lapse graph metric in coordinates.  Positivity and the inverse
are proved for the actual rank-one metric.  The connection formula uses the
coordinate Christoffel symbols of that metric and remains defined when the
gradient of the graph function vanishes.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

namespace WarpedGraph

def metric (base : TensorField) (lapse function : SpatialPoint → ℝ) : TensorField :=
  fun point => base point + lapse point ^ 2 • Matrix.vecMulVec
    (fun index => partialDerivative index function point)
    (fun index => partialDerivative index function point)

def denominator (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  1 + lapse point ^ 2 *
    ((fun index => partialDerivative index function point) ⬝ᵥ
      coordinateGradient base function point)

private theorem rankOne_mulVec (covector vector : SpatialIndex → ℝ) :
    Matrix.vecMulVec covector covector *ᵥ vector =
      (covector ⬝ᵥ vector) • covector := by
  ext index
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc]

private theorem rankOne_denominator_pos {base : CovariantTensor}
    (hbase : base.PosDef) (lapse : ℝ) (covector : SpatialIndex → ℝ) :
    0 < 1 + lapse ^ 2 * (covector ⬝ᵥ (base⁻¹ *ᵥ covector)) := by
  have hquadratic : 0 ≤ covector ⬝ᵥ (base⁻¹ *ᵥ covector) := by
    simpa only [star_trivial] using
      hbase.inv.posSemidef.dotProduct_mulVec_nonneg covector
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg lapse) hquadratic)

private theorem rankOne_inverse {base : CovariantTensor} (hbase : base.PosDef)
    (lapse : ℝ) (covector : SpatialIndex → ℝ) :
    (base + lapse ^ 2 • Matrix.vecMulVec covector covector)⁻¹ =
      base⁻¹ -
        (lapse ^ 2 / (1 + lapse ^ 2 * (covector ⬝ᵥ (base⁻¹ *ᵥ covector)))) •
          Matrix.vecMulVec (base⁻¹ *ᵥ covector) (base⁻¹ *ᵥ covector) := by
  let raised : SpatialIndex → ℝ := base⁻¹ *ᵥ covector
  let quadratic := covector ⬝ᵥ raised
  let weight := 1 + lapse ^ 2 * quadratic
  let factor := lapse ^ 2 / weight
  have hweight : weight ≠ 0 :=
    ne_of_gt (rankOne_denominator_pos hbase lapse covector)
  have hdet : IsUnit base.det := (Matrix.isUnit_iff_isUnit_det base).mp hbase.isUnit
  have hinverse : base * base⁻¹ = 1 := Matrix.mul_nonsing_inv base hdet
  have hraised : base *ᵥ raised = covector := by
    dsimp only [raised]
    rw [Matrix.mulVec_mulVec, hinverse, Matrix.one_mulVec]
  have hright : covector ᵥ* base⁻¹ = raised := by
    rw [← hbase.inv.isHermitian.isSymm.eq, Matrix.vecMul_transpose]
  have hfirst : base * Matrix.vecMulVec raised raised =
      Matrix.vecMulVec covector raised := by
    rw [Matrix.mul_vecMulVec, hraised]
  have hsecond : Matrix.vecMulVec covector covector * base⁻¹ =
      Matrix.vecMulVec covector raised := by
    rw [Matrix.vecMulVec_mul, hright]
  have hthird : Matrix.vecMulVec covector covector * Matrix.vecMulVec raised raised =
      quadratic • Matrix.vecMulVec covector raised := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hfactor : lapse ^ 2 - factor - lapse ^ 2 * factor * quadratic = 0 := by
    have hcancel : factor * weight = lapse ^ 2 := div_mul_cancel₀ _ hweight
    dsimp only [weight] at hcancel
    nlinarith only [hcancel]
  change (base + lapse ^ 2 • Matrix.vecMulVec covector covector)⁻¹ =
    base⁻¹ - factor • Matrix.vecMulVec raised raised
  apply Matrix.inv_eq_right_inv
  rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, hinverse, hfirst, hsecond, hthird]
  calc
    _ = 1 + (lapse ^ 2 - factor - lapse ^ 2 * factor * quadratic) •
        Matrix.vecMulVec covector raised := by
      ext row column
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = 1 := by rw [hfactor]; simp

private theorem rankOne_inverse_covector {base : CovariantTensor}
    (hbase : base.PosDef) (lapse : ℝ) (covector : SpatialIndex → ℝ) :
    (base + lapse ^ 2 • Matrix.vecMulVec covector covector)⁻¹ *ᵥ covector =
      (1 / (1 + lapse ^ 2 * (covector ⬝ᵥ (base⁻¹ *ᵥ covector)))) •
        (base⁻¹ *ᵥ covector) := by
  have hweight := ne_of_gt (rankOne_denominator_pos hbase lapse covector)
  rw [rankOne_inverse hbase, Matrix.sub_mulVec, Matrix.smul_mulVec, rankOne_mulVec]
  rw [dotProduct_comm (base⁻¹ *ᵥ covector) covector]
  ext index
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hweight] <;> ring

theorem metric_posDef (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : (base point).PosDef) :
    (metric base lapse function point).PosDef := by
  apply hbase.add_posSemidef
  apply Matrix.PosSemidef.smul _ (sq_nonneg (lapse point))
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star
    (fun index => partialDerivative index function point)

theorem denominator_pos (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : (base point).PosDef) :
    0 < denominator base lapse function point := by
  exact rankOne_denominator_pos hbase (lapse point)
    (fun index => partialDerivative index function point)

theorem metric_inverse (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : (base point).PosDef) :
    (metric base lapse function point)⁻¹ = (base point)⁻¹ -
      (lapse point ^ 2 / denominator base lapse function point) •
        Matrix.vecMulVec (coordinateGradient base function point)
          (coordinateGradient base function point) := by
  exact rankOne_inverse hbase (lapse point)
    (fun index => partialDerivative index function point)

theorem metric_inverse_covector (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : (base point).PosDef) :
    (metric base lapse function point)⁻¹ *ᵥ
        (fun index => partialDerivative index function point) =
      (1 / denominator base lapse function point) • coordinateGradient base function point := by
  exact rankOne_inverse_covector hbase (lapse point)
    (fun index => partialDerivative index function point)

private def connectionCovector (base : TensorField) (point : SpatialPoint)
    (first second : SpatialIndex) : SpatialIndex → ℝ :=
  fun index => (partialDerivative first (fun other => base other index second) point +
    partialDerivative second (fun other => base other first index) point -
    partialDerivative index (fun other => base other first second) point) / 2

private theorem christoffel_vector (base : TensorField) (point : SpatialPoint)
    (first second : SpatialIndex) :
    (fun index => coordinateChristoffel base point index first second) =
      (base point)⁻¹ *ᵥ connectionCovector base point first second := by
  ext index
  simp only [coordinateChristoffel, connectionCovector, Matrix.mulVec, dotProduct,
    mul_div_assoc, Finset.sum_div]

private theorem lowered_christoffel (base : TensorField) {point : SpatialPoint}
    (hbase : (base point).PosDef) (first second : SpatialIndex) :
    base point *ᵥ (fun index => coordinateChristoffel base point index first second) =
      connectionCovector base point first second := by
  rw [christoffel_vector, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hbase.isUnit),
    Matrix.one_mulVec]

private theorem partial_differentiable {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hfunction : ContDiffAt ℝ 2 function point)
    (index : SpatialIndex) :
    DifferentiableAt ℝ (partialDerivative index function) point := by
  exact ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

theorem metric_contDiffAt_one (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : ContDiffAt ℝ 1 base point)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point) :
    ContDiffAt ℝ 1 (metric base lapse function) point := by
  have hpartial (index : SpatialIndex) :
      ContDiffAt ℝ 1 (partialDerivative index function) point :=
    (hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hbase row)) column).add
    ((hlapse.pow 2).mul ((hpartial row).mul (hpartial column)))

private theorem second_partial_symmetric {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hfunction : ContDiffAt ℝ 2 function point)
    (first second : SpatialIndex) :
    partialDerivative first (partialDerivative second function) point =
      partialDerivative second (partialDerivative first function) point := by
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hfunction,
    Elliptic.secondPartial_eq_fderiv_fderiv hfunction]
  exact hfunction.isSymmSndFDerivAt (by norm_num) _ _

private theorem metric_partial (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint}
    (hbase : ∀ row column, DifferentiableAt ℝ (fun other => base other row column) point)
    (hlapse : DifferentiableAt ℝ lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction row column : SpatialIndex) :
    partialDerivative direction (fun other => metric base lapse function other row column) point =
      partialDerivative direction (fun other => base other row column) point +
      2 * lapse point * partialDerivative direction lapse point *
        partialDerivative row function point * partialDerivative column function point +
      lapse point ^ 2 *
        (partialDerivative direction (partialDerivative row function) point *
            partialDerivative column function point +
          partialDerivative row function point *
            partialDerivative direction (partialDerivative column function) point) := by
  have hrow := partial_differentiable hfunction row
  have hcolumn := partial_differentiable hfunction column
  have hsquare : partialDerivative direction (fun other => lapse other ^ 2) point =
      2 * lapse point * partialDerivative direction lapse point := by
    have hequal : (fun other => lapse other ^ 2) = (fun other => lapse other * lapse other) := by
      funext other
      ring
    rw [hequal, partialDerivative_mul hlapse hlapse]
    ring
  change partialDerivative direction (fun other => base other row column +
    lapse other ^ 2 * (partialDerivative row function other * partialDerivative column function other))
      point = _
  have hadd : partialDerivative direction (fun other => base other row column +
      lapse other ^ 2 * (partialDerivative row function other * partialDerivative column function other))
        point = partialDerivative direction (fun other => base other row column) point +
          partialDerivative direction (fun other => lapse other ^ 2 *
            (partialDerivative row function other * partialDerivative column function other)) point := by
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
      (fderiv_fun_add (hbase row column) ((hlapse.pow 2).mul (hrow.mul hcolumn)))
  have hproduct := partialDerivative_mul
    (f := fun other => lapse other ^ 2)
    (g := fun other => partialDerivative row function other * partialDerivative column function other)
    (hlapse.pow 2) (hrow.mul hcolumn) direction
  have hpartialProduct := partialDerivative_mul
    (f := partialDerivative row function) (g := partialDerivative column function)
    hrow hcolumn direction
  rw [hadd, hproduct, hpartialProduct, hsquare]
  ring

private theorem connection_covector_difference
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hbase : ∀ row column, DifferentiableAt ℝ (fun other => base other row column) point)
    (hlapse : DifferentiableAt ℝ lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (first second : SpatialIndex) :
    connectionCovector (metric base lapse function) point first second -
        metric base lapse function point *ᵥ
          (fun index => coordinateChristoffel base point index first second) =
      (lapse point ^ 2 * coordinateHessian base function point first second +
          lapse point * (partialDerivative first lapse point * partialDerivative second function point +
            partialDerivative second lapse point * partialDerivative first function point)) •
        (fun index => partialDerivative index function point) -
      (lapse point * partialDerivative first function point * partialDerivative second function point) •
        (fun index => partialDerivative index lapse point) := by
  have hlowered := lowered_christoffel base hpositive first second
  have hproduct : metric base lapse function point *ᵥ
      (fun index => coordinateChristoffel base point index first second) =
      connectionCovector base point first second +
        (lapse point ^ 2 * ((fun index => partialDerivative index function point) ⬝ᵥ
          (fun index => coordinateChristoffel base point index first second))) •
            (fun index => partialDerivative index function point) := by
    change (base point + lapse point ^ 2 • Matrix.vecMulVec
      (fun index => partialDerivative index function point)
      (fun index => partialDerivative index function point)) *ᵥ _ = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, rankOne_mulVec, hlowered, smul_smul]
  have hcontract : ((fun index => partialDerivative index function point) ⬝ᵥ
      (fun index => coordinateChristoffel base point index first second)) =
      ∑ index, coordinateChristoffel base point index first second *
        partialDerivative index function point := by
    change (∑ index, partialDerivative index function point *
      coordinateChristoffel base point index first second) = _
    apply Finset.sum_congr rfl
    intro index _
    exact mul_comm _ _
  rw [hproduct, hcontract]
  ext index
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    connectionCovector, coordinateHessian]
  rw [metric_partial base lapse function hbase hlapse hfunction first index second,
    metric_partial base lapse function hbase hlapse hfunction second first index,
    metric_partial base lapse function hbase hlapse hfunction index first second]
  rw [second_partial_symmetric hfunction first index,
    second_partial_symmetric hfunction second index,
    second_partial_symmetric hfunction second first]
  ring

theorem coordinateChristoffel_metric (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (hbase : ∀ row column, DifferentiableAt ℝ (fun other => base other row column) point)
    (hlapse : DifferentiableAt ℝ lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (output first second : SpatialIndex) :
    coordinateChristoffel (metric base lapse function) point output first second -
        coordinateChristoffel base point output first second =
      (lapse point ^ 2 / denominator base lapse function point) *
          coordinateGradient base function point output *
          coordinateHessian base function point first second +
        (lapse point / denominator base lapse function point) *
          coordinateGradient base function point output *
          (partialDerivative first lapse point * partialDerivative second function point +
            partialDerivative second lapse point * partialDerivative first function point) -
        lapse point * partialDerivative first function point * partialDerivative second function point *
          coordinateGradient (metric base lapse function) lapse point output := by
  have hmetric := metric_posDef base lapse function hpositive
  have hinverse : (metric base lapse function point)⁻¹ * metric base lapse function point = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hmetric.isUnit)
  have hdifference :
      (fun index => coordinateChristoffel (metric base lapse function) point index first second) -
          (fun index => coordinateChristoffel base point index first second) =
        (metric base lapse function point)⁻¹ *ᵥ
          (connectionCovector (metric base lapse function) point first second -
            metric base lapse function point *ᵥ
              (fun index => coordinateChristoffel base point index first second)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hinverse, Matrix.one_mulVec,
      ← christoffel_vector]
  rw [connection_covector_difference base lapse function hpositive hbase hlapse hfunction,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    metric_inverse_covector base lapse function hpositive] at hdifference
  have hcomponent := congrFun hdifference output
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcomponent
  have hlapseRaised : ((metric base lapse function point)⁻¹ *ᵥ
      (fun index => partialDerivative index lapse point)) output =
      coordinateGradient (metric base lapse function) lapse point output := rfl
  rw [hlapseRaised] at hcomponent
  rw [hcomponent]
  ring

end WarpedGraph

end

end JSPPenrose
