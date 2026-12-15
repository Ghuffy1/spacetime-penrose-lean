module

public import JSPPenrose.WarpedGraphConnection
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
The covariant derivative of the actual shift covector l² df determines
the auxiliary symmetric tensor used in the warped graph identity.
-/

@[expose] public section

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff

def weight (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ := Real.sqrt (denominator base lapse function point)

def lapseWeight (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ := lapse point * weight base lapse function point

def shiftCovector (lapse function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) : ℝ :=
  lapse point ^ 2 * partialDerivative index function point

def auxiliaryTensor (base : TensorField) (lapse function : SpatialPoint → ℝ) : TensorField :=
  fun point first second =>
    -(lapse point * coordinateHessian base function point first second +
      partialDerivative first lapse point * partialDerivative second function point +
      partialDerivative second lapse point * partialDerivative first function point) /
        weight base lapse function point

def covectorDerivative (base : TensorField) (covector : SpatialPoint → SpatialIndex → ℝ)
    (point : SpatialPoint) (direction index : SpatialIndex) : ℝ :=
  partialDerivative direction (fun other => covector other index) point -
    ∑ output, coordinateChristoffel base point output direction index * covector point output

theorem weight_pos (base : TensorField) (lapse function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) :
    0 < weight base lapse function point := by
  exact Real.sqrt_pos.2 (denominator_pos base lapse function hpositive)

private theorem shift_partial (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction index : SpatialIndex) :
    partialDerivative direction (fun other => shiftCovector lapse function other index) point =
      2 * lapse point * partialDerivative direction lapse point * partialDerivative index function point +
        lapse point ^ 2 * partialDerivative direction (partialDerivative index function) point := by
  have hpartial : DifferentiableAt ℝ (partialDerivative index function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hsquare : partialDerivative direction (fun other => lapse other ^ 2) point =
      2 * lapse point * partialDerivative direction lapse point := by
    have hfunctionEqual : (fun other => lapse other ^ 2) =
        (fun other => lapse other * lapse other) := by funext other; ring
    rw [hfunctionEqual, partialDerivative_mul hlapse hlapse]
    ring
  unfold shiftCovector
  have hsq : DifferentiableAt ℝ (fun y => lapse y ^ 2) point := hlapse.pow 2
  rw [partialDerivative_mul hsq hpartial, hsquare]

theorem covectorDerivative_shiftCovector
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : DifferentiableAt ℝ lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction index : SpatialIndex) :
    covectorDerivative base (shiftCovector lapse function) point direction index =
      lapse point ^ 2 * coordinateHessian base function point direction index +
        2 * lapse point * partialDerivative direction lapse point * partialDerivative index function point := by
  unfold covectorDerivative
  rw [shift_partial lapse function hlapse hfunction]
  have hcontraction : (∑ output, coordinateChristoffel base point output direction index *
      shiftCovector lapse function point output) =
      lapse point ^ 2 * ∑ output, coordinateChristoffel base point output direction index *
        partialDerivative output function point := by
    simp only [shiftCovector, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro output _
    ring
  rw [hcontraction]
  unfold coordinateHessian
  ring

private theorem hessian_symmetric_at
    (base : TensorField) (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (first second : SpatialIndex) :
    coordinateHessian base function point first second =
      coordinateHessian base function point second first := by
  have hconnection (output : SpatialIndex) :
      coordinateChristoffel base point output first second =
        coordinateChristoffel base point output second first := by
    unfold coordinateChristoffel
    congr 1
    apply Finset.sum_congr rfl
    intro contracted _
    rw [hsymmetric contracted second, hsymmetric first contracted, hsymmetric first second]
    ring
  have hpartial : partialDerivative first (partialDerivative second function) point =
      partialDerivative second (partialDerivative first function) point := by
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hfunction,
      Elliptic.secondPartial_eq_fderiv_fderiv hfunction]
    exact hfunction.isSymmSndFDerivAt (by norm_num) _ _
  simp only [coordinateHessian, hpartial, hconnection]

theorem symmetric_covectorDerivative_shiftCovector
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hlapse : DifferentiableAt ℝ lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (first second : SpatialIndex) :
    (covectorDerivative base (shiftCovector lapse function) point first second +
      covectorDerivative base (shiftCovector lapse function) point second first) / 2 =
        -lapseWeight base lapse function point * auxiliaryTensor base lapse function point first second := by
  rw [covectorDerivative_shiftCovector base lapse function hlapse hfunction,
    covectorDerivative_shiftCovector base lapse function hlapse hfunction,
    hessian_symmetric_at base function hsymmetric hfunction second first]
  have hweight := (weight_pos base lapse function hpositive).ne'
  unfold lapseWeight auxiliaryTensor
  field_simp [hweight]
  ring

theorem auxiliaryTensor_symmetric
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hfunction : ContDiffAt ℝ 2 function point) (first second : SpatialIndex) :
    auxiliaryTensor base lapse function point first second =
      auxiliaryTensor base lapse function point second first := by
  unfold auxiliaryTensor
  rw [hessian_symmetric_at base function hsymmetric hfunction first second]
  ring

end

end JSPPenrose.WarpedGraph
