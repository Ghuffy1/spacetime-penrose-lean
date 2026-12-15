module

public import JSPPenrose.CompactFlatHessianEstimate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
A compactly supported scalar has the exact flat Hessian energy identity.
An arbitrary Frobenius defect below one can therefore be absorbed in L2.
The coefficient is allowed to be measurable and enters through its actual
principal contraction.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem matrix_contraction_sq_le_frobenius
    (matrix hessian : CovariantTensor) :
    (matrixContraction matrix hessian) ^ 2 ≤
      (∑ row : SpatialIndex, ∑ column : SpatialIndex, matrix row column ^ 2) *
        ∑ row : SpatialIndex, ∑ column : SpatialIndex, hessian row column ^ 2 := by
  simpa only [matrixContraction, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (SpatialIndex × SpatialIndex))
      (fun pair => matrix pair.1 pair.2) (fun pair => hessian pair.1 pair.2)

private theorem laplacian_eq_defect_add_principal
    (coefficient : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    euclideanLaplacian function point =
      -matrixContraction (coefficient point - 1)
        (fun row column => partialD row (partialD column function) point) -
      principalValue coefficient function point := by
  have hidentity : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (1 : CovariantTensor) row column *
        partialD row (partialD column function) point) =
      euclideanLaplacian function point := by
    simp [euclideanLaplacian, ← partialD_eq_partialDerivative, Matrix.one_apply]
  simp only [matrixContraction, principalValue, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  rw [hidentity]
  ring

private theorem defect_contraction_sq_le
    (coefficient : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (defect : ℝ)
    (hdefect : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    (matrixContraction (coefficient point - 1)
      (fun row column => partialD row (partialD column function) point)) ^ 2 ≤
        defect ^ 2 * hessianSquare function point := by
  have hnonnegative : 0 ≤ hessianSquare function point :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (matrix_contraction_sq_le_frobenius _ _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [Matrix.sub_apply] using hdefect)
      hnonnegative)

theorem compact_hessian_energy_le_of_frobenius_defect
    (coefficient : TensorField) (function : SpatialPoint → ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (hsupport : HasCompactSupport function)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) volume)
    (defect : ℝ) (hdefectNonnegative : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hclose : ∀ point ∈ tsupport function,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    (1 - defect) ^ 2 * (∫ point, hessianSquare function point) ≤
      ∫ point, (principalValue coefficient function point) ^ 2 := by
  classical
  have hzero (point : SpatialPoint) (hpoint : point ∉ tsupport function)
      (row column : SpatialIndex) : partialD row (partialD column function) point = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hpoint (tsupport_partialD_subset column function
        (tsupport_partialD_subset row (partialD column function) h))
  have hsecond (row column : SpatialIndex) :
      Continuous (partialD row (partialD column function)) :=
    (contDiff_partialD (contDiff_partialD hsmooth column) row).continuous
  have hsecondSquare (row column : SpatialIndex) :
      Integrable (fun point => partialD row (partialD column function) point ^ 2) := by
    apply integrable_of_tsupport_subset_compact _ (tsupport function) hsupport
    · exact ((hsecond row column).pow 2).continuousOn
    · intro point hpoint
      by_contra houtside
      apply hpoint
      change partialD row (partialD column function) point ^ 2 = 0
      rw [hzero point houtside, zero_pow two_ne_zero]
  have hhessian : Integrable (hessianSquare function) :=
    integrable_finsetSum _ fun row _ =>
      integrable_finsetSum _ fun column _ => hsecondSquare row column
  have hlaplacian : Integrable (fun point => (euclideanLaplacian function point) ^ 2) := by
    apply integrable_of_tsupport_subset_compact _ (tsupport function) hsupport
    · exact ((continuous_finsetSum _ fun row _ => hsecond row row).pow 2).continuousOn
    · intro point hpoint
      by_contra houtside
      have hvalue : euclideanLaplacian function point = 0 := by
        simp only [euclideanLaplacian, ← partialD_eq_partialDerivative,
          hzero point houtside, Finset.sum_const_zero]
      apply hpoint
      change (euclideanLaplacian function point) ^ 2 = 0
      rw [hvalue, zero_pow two_ne_zero]
  have herror (point : SpatialPoint) :
      (matrixContraction (coefficient point - 1)
        (fun row column => partialD row (partialD column function) point)) ^ 2 ≤
          defect ^ 2 * hessianSquare function point := by
    by_cases hpoint : point ∈ tsupport function
    · exact defect_contraction_sq_le coefficient function point defect (hclose point hpoint)
    · simp only [matrixContraction, hessianSquare, hzero point hpoint,
        mul_zero, zero_pow two_ne_zero, Finset.sum_const_zero, le_refl]
  have hprincipalMeasurable : AEStronglyMeasurable
      (fun point => (principalValue coefficient function point) ^ 2) volume := by
    have hprincipal : AEStronglyMeasurable (principalValue coefficient function) volume := by
      unfold principalValue
      exact (Finset.univ.aestronglyMeasurable_fun_sum fun row _ =>
        Finset.univ.aestronglyMeasurable_fun_sum fun column _ =>
          (hcoefficient row column).mul (hsecond row column).aestronglyMeasurable).neg
    exact hprincipal.pow 2
  have hprincipalBound (point : SpatialPoint) :
      (principalValue coefficient function point) ^ 2 ≤
        2 * (euclideanLaplacian function point) ^ 2 +
          2 * defect ^ 2 * hessianSquare function point := by
    have hidentity := laplacian_eq_defect_add_principal coefficient function point
    have hsquare := sq_nonneg
      (euclideanLaplacian function point -
        matrixContraction (coefficient point - 1)
          (fun row column => partialD row (partialD column function) point))
    have hprincipalValue : principalValue coefficient function point =
        -euclideanLaplacian function point - matrixContraction (coefficient point - 1)
          (fun row column => partialD row (partialD column function) point) := by
      linarith only [hidentity]
    rw [hprincipalValue]
    nlinarith only [hsquare, herror point]
  have hprincipal : Integrable (fun point => (principalValue coefficient function point) ^ 2) := by
    apply ((hlaplacian.const_mul 2).add (hhessian.const_mul (2 * defect ^ 2))).mono'
      hprincipalMeasurable
    exact Eventually.of_forall fun point => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (principalValue coefficient function point)), Pi.add_apply] using hprincipalBound point
  by_cases hdefectZero : defect = 0
  · have hequal : (fun point => (principalValue coefficient function point) ^ 2) =
        fun point => (euclideanLaplacian function point) ^ 2 := by
      funext point
      have herrorZero : matrixContraction (coefficient point - 1)
          (fun row column => partialD row (partialD column function) point) = 0 := by
        have hbound := herror point
        rw [hdefectZero, zero_pow two_ne_zero, zero_mul] at hbound
        exact sq_eq_zero_iff.mp (le_antisymm hbound (sq_nonneg _))
      have hidentity := laplacian_eq_defect_add_principal coefficient function point
      rw [herrorZero, neg_zero, zero_sub] at hidentity
      rw [hidentity, neg_sq]
    rw [hdefectZero, sub_zero, one_pow, one_mul, hequal,
      hessian_energy_eq_laplacian_energy hsmooth hsupport]
  have hdefectPositive : 0 < defect := lt_of_le_of_ne hdefectNonnegative (Ne.symm hdefectZero)
  have hgap : 0 ≤ 1 - defect := sub_nonneg.mpr hdefectSmall.le
  have hweighted (point : SpatialPoint) :
      defect * (1 - defect) * (euclideanLaplacian function point) ^ 2 ≤
        (1 - defect) * defect ^ 2 * hessianSquare function point +
          defect * (principalValue coefficient function point) ^ 2 := by
    have hidentity := laplacian_eq_defect_add_principal coefficient function point
    have herrorScaled := mul_le_mul_of_nonneg_left (herror point) hgap
    have hyoung := sq_nonneg
      ((1 - defect) * matrixContraction (coefficient point - 1)
        (fun row column => partialD row (partialD column function) point) -
        defect * principalValue coefficient function point)
    rw [hidentity]
    nlinarith only [herrorScaled, hyoung]
  have hintegral := integral_mono (hlaplacian.const_mul (defect * (1 - defect)))
    ((hhessian.const_mul ((1 - defect) * defect ^ 2)).add
      (hprincipal.const_mul defect)) hweighted
  change (∫ point, defect * (1 - defect) * (euclideanLaplacian function point) ^ 2) ≤
    ∫ point, (1 - defect) * defect ^ 2 * hessianSquare function point +
      defect * (principalValue coefficient function point) ^ 2 at hintegral
  rw [integral_add (hhessian.const_mul ((1 - defect) * defect ^ 2))
      (hprincipal.const_mul defect),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← hessian_energy_eq_laplacian_energy hsmooth hsupport] at hintegral
  apply (mul_le_mul_iff_right₀ hdefectPositive).mp
  nlinarith only [hintegral]

theorem axial_matrix_frobenius_defect
    (matrix : CovariantTensor) (axis : SpatialPoint) (axial : ℝ)
    (haxis : ‖axis‖ ^ 2 = 1)
    (hmatrix : ∀ row column, matrix row column =
      (1 : CovariantTensor) row column - (1 - axial) * axis row * axis column) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (matrix row column - (1 : CovariantTensor) row column) ^ 2) = (1 - axial) ^ 2 := by
  have hnorm : (∑ row : SpatialIndex, axis row ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact haxis
  have hentry (row column : SpatialIndex) :
      (matrix row column - (1 : CovariantTensor) row column) ^ 2 =
        (1 - axial) ^ 2 * axis row ^ 2 * axis column ^ 2 := by
    rw [hmatrix row column]
    ring
  have hrow (row : SpatialIndex) :
      (∑ column : SpatialIndex, (1 - axial) ^ 2 * axis row ^ 2 * axis column ^ 2) =
        (1 - axial) ^ 2 * axis row ^ 2 := by
    rw [← Finset.mul_sum, hnorm, mul_one]
  calc
    _ = ∑ row : SpatialIndex, (1 - axial) ^ 2 * axis row ^ 2 := by
      apply Finset.sum_congr rfl
      intro row _
      simpa only [hentry] using hrow row
    _ = (1 - axial) ^ 2 := by rw [← Finset.mul_sum, hnorm, mul_one]

theorem compact_axial_hessian_energy
    (lower : ℝ) (hlower : 0 < lower) (hlowerOne : lower ≤ 1)
    (coefficient : TensorField) (axis : SpatialPoint → SpatialPoint)
    (axial function : SpatialPoint → ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (hsupport : HasCompactSupport function)
    (hcoefficient : ∀ row column, AEStronglyMeasurable
      (fun point => coefficient point row column) volume)
    (haxis : ∀ point ∈ tsupport function, ‖axis point‖ ^ 2 = 1)
    (haxial : ∀ point ∈ tsupport function, lower ≤ axial point ∧ axial point ≤ 1)
    (hmatrix : ∀ point ∈ tsupport function, ∀ row column,
      coefficient point row column = (1 : CovariantTensor) row column -
        (1 - axial point) * axis point row * axis point column) :
    lower ^ 2 * (∫ point, hessianSquare function point) ≤
      ∫ point, (principalValue coefficient function point) ^ 2 := by
  have hbound : ∀ point ∈ tsupport function,
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤
          (1 - lower) ^ 2 := by
    intro point hpoint
    rw [axial_matrix_frobenius_defect (coefficient point) (axis point) (axial point)
      (haxis point hpoint) (hmatrix point hpoint)]
    exact (sq_le_sq₀ (sub_nonneg.mpr (haxial point hpoint).2)
      (sub_nonneg.mpr hlowerOne)).mpr (sub_le_sub_left (haxial point hpoint).1 1)
  have henergy := compact_hessian_energy_le_of_frobenius_defect
    coefficient function hsmooth hsupport hcoefficient (1 - lower)
    (sub_nonneg.mpr hlowerOne) (by linarith) hbound
  have hgap : 1 - (1 - lower) = lower := by ring
  rwa [hgap] at henergy

end

end JSPPenrose.CompactFlatHessian

