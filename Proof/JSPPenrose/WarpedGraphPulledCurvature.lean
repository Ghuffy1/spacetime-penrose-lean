module

public import JSPPenrose.WarpedGraphGaussShape
public import JSPPenrose.CovariantHessianCommutation
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Data.Fintype.Option

/-!
The curvature of an explicit rank-four connection along the graph.
Its horizontal and vertical coefficients are constructed from the
original Levi-Civita symbols, the graph differential and the lapse.
-/

@[expose] public section

set_option maxHeartbeats 2800000

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def pulledConnection (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) (direction : SpatialIndex) :
    Matrix (Option SpatialIndex) (Option SpatialIndex) ℝ :=
  fun output input => match output, input with
    | some row, some column => coordinateChristoffel base point row direction column
    | some row, none => -partialDerivative direction function point * coordinateGradient base lapse point row
    | none, some column => partialDerivative direction function point * partialDerivative column lapse point
    | none, none => 0

def pulledCurvature (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) (first second : SpatialIndex) :
    Matrix (Option SpatialIndex) (Option SpatialIndex) ℝ :=
  fun output input =>
    partialDerivative first (fun other => pulledConnection base lapse function other second output input) point -
    partialDerivative second (fun other => pulledConnection base lapse function other first output input) point +
    ∑ contracted, (pulledConnection base lapse function point first output contracted *
        pulledConnection base lapse function point second contracted input -
      pulledConnection base lapse function point second output contracted *
        pulledConnection base lapse function point first contracted input)

private theorem sum_option (expression : Option SpatialIndex → ℝ) :
    (∑ index, expression index) = expression none + ∑ index, expression (some index) := by
  exact Fintype.sum_option expression

private theorem partial_differentiable (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) (index : SpatialIndex) :
    DifferentiableAt ℝ (partialDerivative index scalar) point := by
  simpa only [partialDerivative] using!
    ((hscalar.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection index))).differentiableAt one_ne_zero

private theorem second_partial_swap (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) (first second : SpatialIndex) :
    partialDerivative first (partialDerivative second scalar) point =
      partialDerivative second (partialDerivative first scalar) point := by
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hscalar,
    Elliptic.secondPartial_eq_fderiv_fderiv hscalar]
  exact hscalar.isSymmSndFDerivAt (by norm_num) _ _

theorem pulledCurvature_horizontal
    (base : TensorField) (lapse function : SpatialPoint → ℝ) (point : SpatialPoint)
    (first second row column : SpatialIndex) :
    pulledCurvature base lapse function point first second (some row) (some column) =
      coordinateRiemannComponent base point row first second column := by
  unfold pulledCurvature
  rw [sum_option]
  simp only [pulledConnection]
  change partialDerivative first (fun other => coordinateChristoffel base other row second column) point -
      partialDerivative second (fun other => coordinateChristoffel base other row first column) point +
      ((-partialDerivative first function point * coordinateGradient base lapse point row) *
          (partialDerivative second function point * partialDerivative column lapse point) -
        (-partialDerivative second function point * coordinateGradient base lapse point row) *
          (partialDerivative first function point * partialDerivative column lapse point) +
        ∑ contracted, (coordinateChristoffel base point row first contracted *
            coordinateChristoffel base point contracted second column -
          coordinateChristoffel base point row second contracted *
            coordinateChristoffel base point contracted first column)) = _
  have hzero : (-partialDerivative first function point * coordinateGradient base lapse point row) *
        (partialDerivative second function point * partialDerivative column lapse point) -
      (-partialDerivative second function point * coordinateGradient base lapse point row) *
        (partialDerivative first function point * partialDerivative column lapse point) = 0 := by ring
  rw [hzero, zero_add]
  unfold coordinateRiemannComponent
  congr 1
  apply Finset.sum_congr rfl
  intro contracted _
  ring

theorem pulledCurvature_vertical
    (base : TensorField) (lapse function : SpatialPoint → ℝ) (point : SpatialPoint)
    (first second : SpatialIndex) :
    pulledCurvature base lapse function point first second none none = 0 := by
  unfold pulledCurvature
  rw [sum_option]
  simp only [pulledConnection, partialDerivative_const, mul_zero, sub_self, zero_add]
  have hsum : (∑ contracted, ( (partialDerivative first function point * partialDerivative contracted lapse point) *
        (-partialDerivative second function point * coordinateGradient base lapse point contracted) -
      (partialDerivative second function point * partialDerivative contracted lapse point) *
        (-partialDerivative first function point * coordinateGradient base lapse point contracted))) = 0 := by
    apply Finset.sum_eq_zero
    intro contracted _
    ring
  exact hsum

private theorem gradient_partial (base : TensorField) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hscalar : ContDiffAt ℝ 2 scalar point) (direction output : SpatialIndex) :
    partialDerivative direction (fun other => coordinateGradient base scalar other output) point +
        ∑ index, coordinateChristoffel base point output direction index *
          coordinateGradient base scalar point index =
      ∑ index, (base point)⁻¹ output index * coordinateHessian base scalar point direction index := by
  have h := raised_shift_derivative base (fun _ => (1 : ℝ)) scalar hbase hpositive hsymmetric
    contDiffAt_const hscalar direction output
  simpa only [shiftVector, Pi.one_apply, one_pow, one_smul, shiftCovector, one_mul,
    covectorDerivative, coordinateHessian, vectorDerivative] using h

theorem pulledCurvature_horizontal_vertical
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hlapse : ContDiffAt ℝ 2 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (first second row : SpatialIndex) :
    pulledCurvature base lapse function point first second (some row) none =
      partialDerivative first function point *
          (∑ index, (base point)⁻¹ row index * coordinateHessian base lapse point second index) -
        partialDerivative second function point *
          (∑ index, (base point)⁻¹ row index * coordinateHessian base lapse point first index) := by
  have hgradient := contDiffAt_coordinateGradient_order 1 hbase hlapse hpositive.det_pos.ne'
  have hgrad (index : SpatialIndex) : DifferentiableAt ℝ
      (fun other => coordinateGradient base lapse other index) point :=
    (contDiffAt_pi.mp hgradient index).differentiableAt one_ne_zero
  have hderivative (outer inner : SpatialIndex) :
      partialDerivative outer (fun other => -partialDerivative inner function other *
        coordinateGradient base lapse other row) point =
      -(partialDerivative outer (partialDerivative inner function) point * coordinateGradient base lapse point row +
        partialDerivative inner function point *
          partialDerivative outer (fun other => coordinateGradient base lapse other row) point) := by
    have hsame : (fun other => -partialDerivative inner function other * coordinateGradient base lapse other row) =
        fun other => -(partialDerivative inner function other * coordinateGradient base lapse other row) := by
      funext other
      ring
    rw [hsame, partialDerivative_neg,
      partialDerivative_mul (partial_differentiable function hfunction inner) (hgrad row)]
  unfold pulledCurvature
  rw [sum_option]
  simp only [pulledConnection, mul_zero, sub_zero]
  rw [hderivative first second, hderivative second first, second_partial_swap function hfunction first second]
  have hfirst := gradient_partial base lapse hbase hpositive hsymmetric hlapse first row
  have hsecond := gradient_partial base lapse hbase hpositive hsymmetric hlapse second row
  have hsum : (∑ contracted, (
        coordinateChristoffel base point row first contracted *
            (-partialDerivative second function point * coordinateGradient base lapse point contracted) -
          coordinateChristoffel base point row second contracted *
            (-partialDerivative first function point * coordinateGradient base lapse point contracted))) =
      -partialDerivative second function point *
          (∑ contracted, coordinateChristoffel base point row first contracted * coordinateGradient base lapse point contracted) +
        partialDerivative first function point *
          (∑ contracted, coordinateChristoffel base point row second contracted * coordinateGradient base lapse point contracted) := by
    calc
      _ = ∑ contracted,
          (-partialDerivative second function point * (coordinateChristoffel base point row first contracted *
            coordinateGradient base lapse point contracted) +
            partialDerivative first function point * (coordinateChristoffel base point row second contracted *
              coordinateGradient base lapse point contracted)) := by
        apply Finset.sum_congr rfl
        intro contracted _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  nlinarith only [congrArg (fun value : ℝ => partialDerivative first function point * value) hsecond,
    congrArg (fun value : ℝ => partialDerivative second function point * value) hfirst]

theorem pulledCurvature_vertical_horizontal
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : ContDiffAt ℝ 2 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (first second column : SpatialIndex) :
    pulledCurvature base lapse function point first second none (some column) =
      partialDerivative second function point * coordinateHessian base lapse point first column -
        partialDerivative first function point * coordinateHessian base lapse point second column := by
  have hderivative (outer inner : SpatialIndex) :
      partialDerivative outer (fun other => partialDerivative inner function other *
        partialDerivative column lapse other) point =
      partialDerivative outer (partialDerivative inner function) point * partialDerivative column lapse point +
        partialDerivative inner function point * partialDerivative outer (partialDerivative column lapse) point :=
    partialDerivative_mul (partial_differentiable function hfunction inner)
      (partial_differentiable lapse hlapse column) outer
  unfold pulledCurvature
  rw [sum_option]
  simp only [pulledConnection, sub_zero, zero_mul]
  rw [hderivative first second, hderivative second first, second_partial_swap function hfunction first second]
  have hsum : (∑ contracted, (
        (partialDerivative first function point * partialDerivative contracted lapse point) *
            coordinateChristoffel base point contracted second column -
          (partialDerivative second function point * partialDerivative contracted lapse point) *
            coordinateChristoffel base point contracted first column)) =
      partialDerivative first function point *
          (∑ contracted, coordinateChristoffel base point contracted second column * partialDerivative contracted lapse point) -
        partialDerivative second function point *
          (∑ contracted, coordinateChristoffel base point contracted first column * partialDerivative contracted lapse point) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro contracted _ <;> ring
  rw [hsum]
  unfold coordinateHessian
  ring

end

end JSPPenrose.WarpedGraph
