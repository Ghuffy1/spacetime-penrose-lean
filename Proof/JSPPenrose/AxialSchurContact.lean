module

public import JSPPenrose.AxialSchurBounds
public import JSPPenrose.EuclideanJointContact
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
At an aligned Euclidean two-point maximum, the explicit transverse
factors can be paired. The remaining axial factors use opposite signs.
Their contribution is negative for a concave logarithmic modulus.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AxialSchur

noncomputable section

open Set Matrix
open scoped BigOperators ContDiff RealInnerProductSpace Topology Matrix

local notation "E" => EuclideanSpace ℝ (Fin 3)

def coordinateContraction (matrix : Matrix3) (form : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ row, ∑ col, matrix row col * form
    (EuclideanSpace.basisFun (Fin 3) ℝ row) (EuclideanSpace.basisFun (Fin 3) ℝ col)

private theorem contraction_rank_one (vector : Vector3)
    (form : E →L[ℝ] E →L[ℝ] ℝ) :
    coordinateContraction (Matrix.vecMulVec vector vector) form =
      form (WithLp.toLp 2 vector) (WithLp.toLp 2 vector) := by
  have hvector : (WithLp.toLp 2 vector : E) =
      ∑ index, vector index • EuclideanSpace.basisFun (Fin 3) ℝ index := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (WithLp.toLp 2 vector)).symm
  rw [hvector]
  simp [coordinateContraction, Matrix.vecMulVec, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    Finset.mul_sum, smul_eq_mul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem contraction_add (first second : Matrix3)
    (form : E →L[ℝ] E →L[ℝ] ℝ) :
    coordinateContraction (first + second) form =
      coordinateContraction first form + coordinateContraction second form := by
  simp [coordinateContraction, add_mul, Finset.sum_add_distrib]

private theorem contraction_smul (scalar : ℝ) (matrix : Matrix3)
    (form : E →L[ℝ] E →L[ℝ] ℝ) :
    coordinateContraction (scalar • matrix) form = scalar * coordinateContraction matrix form := by
  simp [coordinateContraction, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem form_scaled_diagonal (scalar : ℝ) (vector : E)
    (form : E →L[ℝ] E →L[ℝ] ℝ) :
    form (scalar • vector) (scalar • vector) = scalar ^ 2 * form vector vector := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem contraction_factors (matrix : Matrix3) (hmatrix : matrix.PosDef)
    (form : E →L[ℝ] E →L[ℝ] ℝ) :
    coordinateContraction matrix form =
      form (WithLp.toLp 2 (firstColumn matrix)) (WithLp.toLp 2 (firstColumn matrix)) +
      form (WithLp.toLp 2 (secondColumn matrix)) (WithLp.toLp 2 (secondColumn matrix)) +
      axialRemainder matrix * form (WithLp.toLp 2 (![1, 0, 0] : Vector3))
        (WithLp.toLp 2 (![1, 0, 0] : Vector3)) := by
  calc
    _ = coordinateContraction
        (Matrix.vecMulVec (firstColumn matrix) (firstColumn matrix) +
         Matrix.vecMulVec (secondColumn matrix) (secondColumn matrix) +
         axialRemainder matrix • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]) form :=
      congrArg (fun coefficient => coordinateContraction coefficient form)
        (positive_matrix_factor matrix hmatrix).2.2.2
    _ = _ := by
      rw [contraction_add, contraction_add, contraction_smul,
        contraction_rank_one, contraction_rank_one, contraction_rank_one]

theorem joint_contact_contraction_bound
    (f : E → ℝ) (psi : ℝ → ℝ) (x y : E) (hne : x ≠ y)
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hpsi : ContDiffAt ℝ 2 psi ‖x - y‖)
    (hmaximum : IsLocalMax (fun pair : E × E =>
      f pair.1 - f pair.2 - psi ‖pair.1 - pair.2‖) (x, y))
    (haxis : ‖x - y‖⁻¹ • (x - y) = WithLp.toLp 2 (![1, 0, 0] : Vector3))
    (first second : Matrix3) (hfirst : first.PosDef) (hsecond : second.PosDef)
    (k : ℝ) (hk : 0 ≤ k) (hq : 0 ≤ deriv psi ‖x - y‖)
    (hlogarithmic : fderiv ℝ (fderiv ℝ psi) ‖x - y‖ 1 1 =
      -k * (deriv psi ‖x - y‖) ^ 2) :
    coordinateContraction first (fderiv ℝ (fderiv ℝ f) x) -
      coordinateContraction second (fderiv ℝ (fderiv ℝ f) y) ≤
        (deriv psi ‖x - y‖ / ‖x - y‖) *
          (‖WithLp.toLp 2 (firstColumn first) - WithLp.toLp 2 (firstColumn second)‖ ^ 2 +
           ‖WithLp.toLp 2 (secondColumn first) - WithLp.toLp 2 (secondColumn second)‖ ^ 2) -
        k * (deriv psi ‖x - y‖) ^ 2 *
          (axialRemainder first + axialRemainder second) := by
  let axis : E := WithLp.toLp 2 (![1, 0, 0] : Vector3)
  let leftFirst : E := WithLp.toLp 2 (firstColumn first)
  let rightFirst : E := WithLp.toLp 2 (firstColumn second)
  let leftSecond : E := WithLp.toLp 2 (secondColumn first)
  let rightSecond : E := WithLp.toLp 2 (secondColumn second)
  let leftRoot := Real.sqrt (axialRemainder first)
  let rightRoot := Real.sqrt (axialRemainder second)
  let q := deriv psi ‖x - y‖
  let r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hquotient : 0 ≤ q / r := div_nonneg hq hr.le
  have hcoefficient : 0 ≤ k * q ^ 2 + q / r :=
    add_nonneg (mul_nonneg hk (sq_nonneg q)) hquotient
  have hrootFirst : 0 < leftRoot :=
    Real.sqrt_pos.mpr (positive_matrix_factor first hfirst).2.2.1
  have hrootSecond : 0 < rightRoot :=
    Real.sqrt_pos.mpr (positive_matrix_factor second hsecond).2.2.1
  have hrootFirstSquare : leftRoot ^ 2 = axialRemainder first :=
    Real.sq_sqrt (positive_matrix_factor first hfirst).2.2.1.le
  have hrootSecondSquare : rightRoot ^ 2 = axialRemainder second :=
    Real.sq_sqrt (positive_matrix_factor second hsecond).2.2.1.le
  have haxisVector : axis = EuclideanSpace.single 0 1 := by
    ext index
    fin_cases index <;> simp [axis, EuclideanSpace.single, PiLp.single_apply]
  have haxisNorm : ‖axis‖ = 1 := by
    rw [haxisVector]
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have haxisInner : inner ℝ axis axis = 1 := by
    rw [real_inner_self_eq_norm_sq, haxisNorm, one_pow]
  have htransverse (left right : E) :
      fderiv ℝ (fderiv ℝ f) x left left - fderiv ℝ (fderiv ℝ f) y right right ≤
        (q / r) * ‖left - right‖ ^ 2 := by
    have h := EuclideanJointContact.joint_endpoint_logarithmic_bound
      f psi x y hne hfx hfy hpsi hmaximum k hlogarithmic left right
    dsimp only at h
    rw [haxis] at h
    change _ ≤ -k * q ^ 2 * (inner ℝ axis (left - right)) ^ 2 +
      (q / r) * (‖left - right‖ ^ 2 - (inner ℝ axis (left - right)) ^ 2) at h
    have hnonnegative := mul_nonneg hcoefficient (sq_nonneg (inner ℝ axis (left - right)))
    nlinarith
  have hfirstBound := htransverse leftFirst rightFirst
  have hsecondBound := htransverse leftSecond rightSecond
  have haxial := EuclideanJointContact.joint_endpoint_logarithmic_bound
    f psi x y hne hfx hfy hpsi hmaximum k hlogarithmic
      (leftRoot • axis) (-(rightRoot • axis))
  dsimp only at haxial
  rw [haxis] at haxial
  have hdifference : leftRoot • axis - -(rightRoot • axis) =
      (leftRoot + rightRoot) • axis := by
    rw [sub_neg_eq_add, add_smul]
  have hinner : inner ℝ axis (leftRoot • axis - -(rightRoot • axis)) =
      leftRoot + rightRoot := by
    rw [hdifference, real_inner_smul_right, haxisInner, mul_one]
  have hnorm : ‖leftRoot • axis - -(rightRoot • axis)‖ ^ 2 =
      (leftRoot + rightRoot) ^ 2 := by
    rw [hdifference, norm_smul, haxisNorm, mul_one, Real.norm_of_nonneg
      (add_nonneg hrootFirst.le hrootSecond.le)]
  have hleftValue : fderiv ℝ (fderiv ℝ f) x (leftRoot • axis) (leftRoot • axis) =
      axialRemainder first * fderiv ℝ (fderiv ℝ f) x axis axis := by
    rw [form_scaled_diagonal, hrootFirstSquare]
  have hrightValue : fderiv ℝ (fderiv ℝ f) y (-(rightRoot • axis)) (-(rightRoot • axis)) =
      axialRemainder second * fderiv ℝ (fderiv ℝ f) y axis axis := by
    calc
      _ = fderiv ℝ (fderiv ℝ f) y ((-rightRoot) • axis) ((-rightRoot) • axis) := by
        rw [neg_smul]
      _ = (-rightRoot) ^ 2 * fderiv ℝ (fderiv ℝ f) y axis axis := form_scaled_diagonal _ _ _
      _ = _ := by rw [neg_sq, hrootSecondSquare]
  change _ ≤ -k * q ^ 2 * (inner ℝ axis (leftRoot • axis - -(rightRoot • axis))) ^ 2 +
    (q / r) * (‖leftRoot • axis - -(rightRoot • axis)‖ ^ 2 -
      (inner ℝ axis (leftRoot • axis - -(rightRoot • axis))) ^ 2) at haxial
  rw [hinner, hnorm, sub_self, mul_zero, add_zero, hleftValue, hrightValue] at haxial
  have hrootBound : axialRemainder first + axialRemainder second ≤
      (leftRoot + rightRoot) ^ 2 := by
    nlinarith [mul_nonneg hrootFirst.le hrootSecond.le]
  have hnegative := mul_le_mul_of_nonpos_left hrootBound
    (neg_nonpos.mpr (mul_nonneg hk (sq_nonneg q)))
  rw [contraction_factors first hfirst, contraction_factors second hsecond]
  change _ ≤ (q / r) * (‖leftFirst - rightFirst‖ ^ 2 + ‖leftSecond - rightSecond‖ ^ 2) -
    k * q ^ 2 * (axialRemainder first + axialRemainder second)
  linarith

end

end JSPPenrose.AxialSchur
