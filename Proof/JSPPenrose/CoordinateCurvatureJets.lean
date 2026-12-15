module

public import JSPPenrose.CollarBlockConnection
public import JSPPenrose.CurvatureDivergence

/-!
The coordinate Ricci and scalar curvatures expressed through the actual
metric value, its first derivative and its second derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def metricChristoffelJet (metric : CovariantTensor) (firstJet : SpatialIndex → CovariantTensor)
    (upper first second : SpatialIndex) : ℝ :=
  (∑ lower, metric⁻¹ upper lower *
    (firstJet first lower second + firstJet second first lower - firstJet lower first second)) / 2

def metricChristoffelDerivativeJet (metric : CovariantTensor) (firstJet : SpatialIndex → CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor)
    (direction upper first second : SpatialIndex) : ℝ :=
  (∑ lower, (
    (-(∑ row, ∑ column, metric⁻¹ upper row * firstJet direction row column * metric⁻¹ column lower)) *
      (firstJet first lower second + firstJet second first lower - firstJet lower first second) +
    metric⁻¹ upper lower *
      (secondJet direction first lower second + secondJet direction second first lower -
        secondJet direction lower first second))) / 2

def metricRicciJet (metric : CovariantTensor) (firstJet : SpatialIndex → CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor) (first second : SpatialIndex) : ℝ :=
  (∑ upper, (metricChristoffelDerivativeJet metric firstJet secondJet upper upper first second -
    metricChristoffelDerivativeJet metric firstJet secondJet second upper first upper)) +
  ∑ upper, ∑ middle,
    (metricChristoffelJet metric firstJet upper upper middle * metricChristoffelJet metric firstJet middle first second -
      metricChristoffelJet metric firstJet upper second middle * metricChristoffelJet metric firstJet middle first upper)

def metricScalarCurvatureJet (metric : CovariantTensor) (firstJet : SpatialIndex → CovariantTensor)
    (secondJet : SpatialIndex → SpatialIndex → CovariantTensor) : ℝ :=
  ∑ first, ∑ second, metric⁻¹ first second * metricRicciJet metric firstJet secondJet first second

theorem partialDerivative_metricInverse_entry {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (direction row column : SpatialIndex) :
    partialDerivative direction (fun other => (metric other)⁻¹ row column) point =
      -(∑ first, ∑ second, (metric point)⁻¹ row first *
        tensorPartialDerivative direction metric point first second * (metric point)⁻¹ second column) := by
  have hequality := congrArg (fun tensor : CovariantTensor => tensor row column)
    (tensorPartialDerivative_inverse hmetric hdet direction)
  simp only [tensorPartialDerivative, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at hequality
  calc
    _ = -(∑ second, ∑ first, (metric point)⁻¹ row first *
        partialDerivative direction (fun other => metric other first second) point *
          (metric point)⁻¹ second column) := hequality
    _ = _ := by rw [Finset.sum_comm]; rfl

theorem partialDerivative_coordinateChristoffel {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (direction upper first second : SpatialIndex) :
    partialDerivative direction (fun other => coordinateChristoffel metric other upper first second) point =
      metricChristoffelDerivativeJet (metric point) (fun index => tensorPartialDerivative index metric point)
        (fun first second => tensorPartialDerivative first (tensorPartialDerivative second metric) point)
        direction upper first second := by
  have hinverse (row column : SpatialIndex) : DifferentiableAt ℝ
      (fun other => (metric other)⁻¹ row column) point :=
    ((tensorEntryMap row column).contDiff.contDiffAt.comp point
      (contDiffAt_tensor_inverse hmetric hdet)).differentiableAt (by simp)
  have hpartial (index row column : SpatialIndex) : DifferentiableAt ℝ
      (partialDerivative index (fun other => metric other row column)) point :=
    ((((tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hbracket (lower : SpatialIndex) : DifferentiableAt ℝ
      (fun other => partialDerivative first (fun y => metric y lower second) other +
        partialDerivative second (fun y => metric y first lower) other -
        partialDerivative lower (fun y => metric y first second) other) point :=
    ((hpartial first lower second).add (hpartial second first lower)).sub (hpartial lower first second)
  have hsum : DifferentiableAt ℝ
      (fun other => ∑ lower, (metric other)⁻¹ upper lower *
        (partialDerivative first (fun y => metric y lower second) other +
          partialDerivative second (fun y => metric y first lower) other -
          partialDerivative lower (fun y => metric y first second) other)) point :=
    DifferentiableAt.fun_sum fun lower _ => (hinverse upper lower).mul (hbracket lower)
  have hdivision : partialDerivative direction (fun other => coordinateChristoffel metric other upper first second)
      point = (1 / 2 : ℝ) * partialDerivative direction
        (fun other => ∑ lower, (metric other)⁻¹ upper lower *
          (partialDerivative first (fun y => metric y lower second) other +
            partialDerivative second (fun y => metric y first lower) other -
            partialDerivative lower (fun y => metric y first second) other)) point := by
    have hfunction : (fun other => coordinateChristoffel metric other upper first second) =
        (fun other => (1 / 2 : ℝ) * ∑ lower,
          (metric other)⁻¹ upper lower *
            (partialDerivative first (fun y => metric y lower second) other +
              partialDerivative second (fun y => metric y first lower) other -
              partialDerivative lower (fun y => metric y first second) other)) := by
      funext other
      unfold coordinateChristoffel
      ring
    rw [hfunction]
    have h := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
      (fderiv_const_mul hsum (1 / 2 : ℝ))
    simpa only [partialDerivative, ContinuousLinearMap.smul_apply, smul_eq_mul] using h
  rw [hdivision]
  have hsumDerivative := partialDerivative_sum
    (f := fun lower other => (metric other)⁻¹ upper lower *
      (partialDerivative first (fun y => metric y lower second) other +
        partialDerivative second (fun y => metric y first lower) other -
        partialDerivative lower (fun y => metric y first second) other)) Finset.univ
    (fun lower _ => (hinverse upper lower).mul (hbracket lower)) direction
  rw [hsumDerivative]
  unfold metricChristoffelDerivativeJet
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro lower _
  have hbracketDerivative := partialDerivative_sub
    (f := fun other => partialDerivative first (fun y => metric y lower second) other +
      partialDerivative second (fun y => metric y first lower) other)
    (g := partialDerivative lower (fun y => metric y first second))
    ((hpartial first lower second).add (hpartial second first lower))
    (hpartial lower first second) direction
  have hproduct := partialDerivative_mul
    (f := fun other => (metric other)⁻¹ upper lower)
    (g := fun other => partialDerivative first (fun y => metric y lower second) other +
      partialDerivative second (fun y => metric y first lower) other -
      partialDerivative lower (fun y => metric y first second) other)
    (hinverse upper lower) (hbracket lower) direction
  rw [hproduct, hbracketDerivative]
  rw [partialDerivative_metricInverse_entry hmetric hdet]
  have hadd := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
    (fderiv_fun_add (hpartial first lower second) (hpartial second first lower))
  change partialDerivative direction
      (fun other => partialDerivative first (fun y => metric y lower second) other +
        partialDerivative second (fun y => metric y first lower) other) point =
    partialDerivative direction (partialDerivative first (fun y => metric y lower second)) point +
      partialDerivative direction (partialDerivative second (fun y => metric y first lower)) point at hadd
  rw [hadd]
  unfold tensorPartialDerivative
  ring

theorem coordinateScalarCurvature_eq_metricJet {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    coordinateScalarCurvature metric point =
      metricScalarCurvatureJet (metric point) (fun index => tensorPartialDerivative index metric point)
        (fun first second => tensorPartialDerivative first (tensorPartialDerivative second metric) point) := by
  unfold coordinateScalarCurvature coordinateRicci metricScalarCurvatureJet metricRicciJet
  simp_rw [partialDerivative_coordinateChristoffel hmetric hdet]
  change (∑ first, ∑ second, (metric point)⁻¹ first second *
    ((∑ upper, (metricChristoffelDerivativeJet (metric point) (fun index => tensorPartialDerivative index metric point)
        (fun first second => tensorPartialDerivative first (tensorPartialDerivative second metric) point)
        upper upper first second -
      metricChristoffelDerivativeJet (metric point) (fun index => tensorPartialDerivative index metric point)
        (fun first second => tensorPartialDerivative first (tensorPartialDerivative second metric) point)
        second upper first upper)) +
      ∑ upper, ∑ middle,
        (metricChristoffelJet (metric point) (fun index => tensorPartialDerivative index metric point) upper upper middle *
            metricChristoffelJet (metric point) (fun index => tensorPartialDerivative index metric point) middle first second -
          metricChristoffelJet (metric point) (fun index => tensorPartialDerivative index metric point) upper second middle *
            metricChristoffelJet (metric point) (fun index => tensorPartialDerivative index metric point) middle first upper))) = _
  rfl

end

end JSPPenrose.CollarCoordinates
