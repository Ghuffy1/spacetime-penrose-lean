module

public import JSPPenrose.WarpedGraphShift
public import JSPPenrose.CurvatureDivergence

/-!
Commutation of the actual covariant Hessian in coordinate directions.
The curvature term is expressed using the same Christoffel convention
as the coordinate Ricci tensor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter
open scoped BigOperators ContDiff Topology

def coordinateTensorDerivative (metric tensor : TensorField)
    (point : SpatialPoint) (direction first second : SpatialIndex) : ℝ :=
  partialDerivative direction (fun other => tensor other first second) point -
    (∑ output, coordinateChristoffel metric point output direction first * tensor point output second) -
    ∑ output, coordinateChristoffel metric point output direction second * tensor point first output

def coordinateRiemannComponent (metric : TensorField) (point : SpatialPoint)
    (output first second last : SpatialIndex) : ℝ :=
  partialDerivative first (fun other => coordinateChristoffel metric other output second last) point -
    partialDerivative second (fun other => coordinateChristoffel metric other output first last) point +
    ∑ contracted,
      (coordinateChristoffel metric point contracted second last *
          coordinateChristoffel metric point output first contracted -
        coordinateChristoffel metric point contracted first last *
          coordinateChristoffel metric point output second contracted)

private theorem second_partial_swap
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) (first second : SpatialIndex) :
    partialDerivative first (partialDerivative second scalar) point =
      partialDerivative second (partialDerivative first scalar) point := by
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hscalar,
    Elliptic.secondPartial_eq_fderiv_fderiv hscalar]
  exact hscalar.isSymmSndFDerivAt (by norm_num) _ _

private theorem christoffel_lower_swap (metric : TensorField) (point : SpatialPoint)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (output first second : SpatialIndex) :
    coordinateChristoffel metric point output first second =
      coordinateChristoffel metric point output second first := by
  unfold coordinateChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro contracted _
  rw [hsymmetric contracted second, hsymmetric first contracted, hsymmetric first second]
  ring

theorem coordinateTensorDerivative_hessian_commute
    (metric : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first))
    (hconnection : ∀ output first second, DifferentiableAt ℝ
      (fun other => coordinateChristoffel metric other output first second) point)
    (hscalar : ContDiffAt ℝ 3 scalar point) (first second last : SpatialIndex) :
    coordinateTensorDerivative metric (coordinateHessian metric scalar) point first second last -
      coordinateTensorDerivative metric (coordinateHessian metric scalar) point second first last =
        -(∑ output, coordinateRiemannComponent metric point output first second last *
          partialDerivative output scalar point) := by
  have hpartial (index : SpatialIndex) : ContDiffAt ℝ 2 (partialDerivative index scalar) point := by
    simpa only [partialDerivative] using!
      (hscalar.fderiv_right (m := 2) (by norm_num)).clm_apply
        (contDiffAt_const (c := spatialDirection index))
  have hthird := second_partial_swap (partialDerivative last scalar) (hpartial last) first second
  have hderivative (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => coordinateHessian metric scalar other row column) point =
        partialDerivative direction (partialDerivative row (partialDerivative column scalar)) point -
          ∑ output,
            (partialDerivative direction
                (fun other => coordinateChristoffel metric other output row column) point *
                partialDerivative output scalar point +
              coordinateChristoffel metric point output row column *
                partialDerivative direction (partialDerivative output scalar) point) := by
    have hsecond : DifferentiableAt ℝ (partialDerivative row (partialDerivative column scalar)) point := by
      simpa only [partialDerivative] using!
        (((hpartial column).fderiv_right (m := 1) (by norm_num)).clm_apply
          (contDiffAt_const (c := spatialDirection row))).differentiableAt one_ne_zero
    have hproducts (output : SpatialIndex) : DifferentiableAt ℝ
        (fun other => coordinateChristoffel metric other output row column *
          partialDerivative output scalar other) point := by
      simpa only [Pi.mul_apply] using!
        (hconnection output row column).mul ((hpartial output).differentiableAt (by norm_num))
    unfold coordinateHessian
    rw [partialDerivative_sub hsecond
      (DifferentiableAt.fun_sum (u := Finset.univ) (fun output _ => hproducts output)) direction]
    rw [partialDerivative_sum
      (f := fun output other => coordinateChristoffel metric other output row column *
        partialDerivative output scalar other)
      Finset.univ (fun output _ => hproducts output) direction]
    apply congrArg (fun value : ℝ =>
      partialDerivative direction (partialDerivative row (partialDerivative column scalar)) point - value)
    apply Finset.sum_congr rfl
    intro output _
    exact partialDerivative_mul (hconnection output row column)
      ((hpartial output).differentiableAt (by norm_num)) direction
  have hproducts :
      (∑ output, (∑ contracted,
        (coordinateChristoffel metric point contracted second last *
            coordinateChristoffel metric point output first contracted -
          coordinateChristoffel metric point contracted first last *
            coordinateChristoffel metric point output second contracted)) *
          partialDerivative output scalar point) =
      ∑ contracted, ∑ output,
        (coordinateChristoffel metric point contracted second last *
            coordinateChristoffel metric point output first contracted -
          coordinateChristoffel metric point contracted first last *
            coordinateChristoffel metric point output second contracted) *
          partialDerivative output scalar point := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold coordinateTensorDerivative
  rw [hderivative first second last, hderivative second first last, hthird]
  simp only [fun output => christoffel_lower_swap metric point hsymmetric output first second]
  simp only [coordinateHessian, coordinateRiemannComponent,
    sub_mul, mul_sub, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc] at hproducts
  linarith only [hproducts]

end

end JSPPenrose
