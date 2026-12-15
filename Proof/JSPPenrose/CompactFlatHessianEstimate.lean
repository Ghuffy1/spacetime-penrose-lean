module

public import JSPPenrose.ScalarSourceH1
public import JSPPenrose.LaplacianEuclideanComparison
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
An explicit compact-support estimate for principal matrices close to the
identity. The constant is numerical and independent of the matrix field.
The proof first identifies the flat Hessian energy with the Laplacian
energy by two integrations by parts, then absorbs the matrix error.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

def hessianSquare (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (partialD first (partialD second function) point) ^ 2

def matrixContraction (matrix hessian : CovariantTensor) : ℝ :=
  ∑ first : SpatialIndex, ∑ second : SpatialIndex,
    matrix first second * hessian first second

def principalValue (coefficient : TensorField) (function : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  -∑ first : SpatialIndex, ∑ second : SpatialIndex,
    coefficient point first second * partialD first (partialD second function) point

theorem partialD_commute_at {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hsmooth : ContDiffAt ℝ 2 function point) (first second : SpatialIndex) :
    partialD first (partialD second function) point =
      partialD second (partialD first function) point := by
  have hderivative : DifferentiableAt ℝ (fderiv ℝ function) point :=
    (hsmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymmetric := hsmooth.isSymmSndFDerivAt (by norm_num)
    (spatialDirection first) (spatialDirection second)
  unfold partialD
  rw [fderiv_clm_apply hderivative (differentiableAt_const _),
    fderiv_clm_apply hderivative (differentiableAt_const _)]
  simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, spatialDirection] using hsymmetric

theorem partialD_commute {function : SpatialPoint → ℝ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function) (first second : SpatialIndex) :
    partialD first (partialD second function) =
      partialD second (partialD first function) := by
  funext point
  exact partialD_commute_at (hsmooth.contDiffAt.of_le (by simp)) first second

private theorem integrable_product {first second : SpatialPoint → ℝ}
    (hfirst : ContDiff ℝ (⊤ : ℕ∞) first)
    (hsecond : ContDiff ℝ (⊤ : ℕ∞) second)
    (hsupport : HasCompactSupport second) :
    Integrable (fun point => first point * second point) :=
  (hfirst.continuous.mul hsecond.continuous).integrable_of_hasCompactSupport
    hsupport.mul_left

private theorem integral_partial_product {first second : SpatialPoint → ℝ}
    (hfirst : ContDiff ℝ (⊤ : ℕ∞) first)
    (hsecond : ContDiff ℝ (⊤ : ℕ∞) second)
    (hsupport : HasCompactSupport second) (index : SpatialIndex) :
    (∫ point, first point * partialD index second point) =
      -∫ point, partialD index first point * second point := by
  simpa only [partialD] using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_product (contDiff_partialD hfirst index) hsecond hsupport)
      (integrable_product hfirst (contDiff_partialD hsecond index)
        (hasCompactSupport_partialD hsupport index))
      (integrable_product hfirst hsecond hsupport)
      (fun point _ => (hfirst.differentiable (by simp) point))
      (fun point _ => (hsecond.differentiable (by simp) point)))

theorem mixed_second_energy_eq_diagonal_product
    {function : SpatialPoint → ℝ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (hsupport : HasCompactSupport function) (first second : SpatialIndex) :
    (∫ point, (partialD first (partialD second function) point) ^ 2) =
      ∫ point, partialD first (partialD first function) point *
        partialD second (partialD second function) point := by
  have hfirst := contDiff_partialD hsmooth first
  have hsecond := contDiff_partialD hsmooth second
  have hsecondSupport := hasCompactSupport_partialD hsupport second
  have htriple : partialD first (partialD first (partialD second function)) =
      partialD second (partialD first (partialD first function)) := by
    rw [partialD_commute hsmooth first second]
    exact partialD_commute hfirst first second
  have hleft := integral_partial_product (contDiff_partialD hsecond first)
    hsecond hsecondSupport first
  have hright := integral_partial_product (contDiff_partialD hfirst first)
    hsecond hsecondSupport second
  rw [htriple] at hleft
  simpa only [pow_two] using hleft.trans hright.symm

theorem hessian_energy_eq_laplacian_energy
    {function : SpatialPoint → ℝ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (hsupport : HasCompactSupport function) :
    (∫ point, hessianSquare function point) =
      ∫ point, (euclideanLaplacian function point) ^ 2 := by
  have hsecond (first second : SpatialIndex) :
      Integrable (fun point => (partialD first (partialD second function) point) ^ 2) := by
    have hcont := contDiff_partialD (contDiff_partialD hsmooth second) first
    have hcompact := hasCompactSupport_partialD
      (hasCompactSupport_partialD hsupport second) first
    simpa only [pow_two] using integrable_product hcont hcont hcompact
  have hproduct (first second : SpatialIndex) : Integrable (fun point =>
      partialD first (partialD first function) point *
        partialD second (partialD second function) point) :=
    integrable_product (contDiff_partialD (contDiff_partialD hsmooth first) first)
      (contDiff_partialD (contDiff_partialD hsmooth second) second)
      (hasCompactSupport_partialD (hasCompactSupport_partialD hsupport second) second)
  calc
    _ = ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        ∫ point, (partialD first (partialD second function) point) ^ 2 := by
      unfold hessianSquare
      rw [integral_finsetSum _ (fun first _ =>
        integrable_finsetSum _ (fun second _ => hsecond first second))]
      apply Finset.sum_congr rfl
      intro first _
      exact integral_finsetSum _ (fun second _ => hsecond first second)
    _ = ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        ∫ point, partialD first (partialD first function) point *
          partialD second (partialD second function) point := by
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      exact mixed_second_energy_eq_diagonal_product hsmooth hsupport first second
    _ = ∫ point, ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        partialD first (partialD first function) point *
          partialD second (partialD second function) point := by
      rw [integral_finsetSum _ (fun first _ =>
        integrable_finsetSum _ (fun second _ => hproduct first second))]
      apply Finset.sum_congr rfl
      intro first _
      exact (integral_finsetSum _ (fun second _ => hproduct first second)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        simp only [euclideanLaplacian, ← partialD_eq_partialDerivative, pow_two,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]

theorem matrix_contraction_sq_le
    (matrix hessian : CovariantTensor) (bound : ℝ) (hbound : 0 ≤ bound)
    (hentries : ∀ first second, |matrix first second| ≤ bound) :
    (matrixContraction matrix hessian) ^ 2 ≤
      9 * bound ^ 2 * ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (hessian first second) ^ 2 := by
  have hmatrix : (∑ pair : SpatialIndex × SpatialIndex,
      (matrix pair.1 pair.2) ^ 2) ≤ 9 * bound ^ 2 := by
    calc
      _ ≤ ∑ _pair : SpatialIndex × SpatialIndex, bound ^ 2 := by
        apply Finset.sum_le_sum
        intro pair _
        have h := (sq_le_sq₀ (abs_nonneg (matrix pair.1 pair.2)) hbound).mpr
          (hentries pair.1 pair.2)
        simpa only [sq_abs] using h
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SpatialIndex × SpatialIndex))
    (fun pair => matrix pair.1 pair.2) (fun pair => hessian pair.1 pair.2)
  have hsum : 0 ≤ ∑ pair : SpatialIndex × SpatialIndex, (hessian pair.1 pair.2) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs' : (matrixContraction matrix hessian) ^ 2 ≤
      (∑ first : SpatialIndex, ∑ second : SpatialIndex, (matrix first second) ^ 2) *
        ∑ first : SpatialIndex, ∑ second : SpatialIndex, (hessian first second) ^ 2 := by
    simpa only [matrixContraction, Fintype.sum_prod_type] using hcs
  exact hcs'.trans (by simpa only [Fintype.sum_prod_type] using
    mul_le_mul_of_nonneg_right hmatrix hsum)

theorem laplacian_sq_le_half_hessian_add_principal
    (coefficient : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hclose : ∀ first second,
      |coefficient point first second - (1 : CovariantTensor) first second| ≤ 1 / 6) :
    (euclideanLaplacian function point) ^ 2 ≤
      (1 / 2 : ℝ) * hessianSquare function point +
        2 * (principalValue coefficient function point) ^ 2 := by
  let hessian : CovariantTensor := fun first second =>
    partialD first (partialD second function) point
  let error := matrixContraction (coefficient point - 1) hessian
  have herror : error ^ 2 ≤ (1 / 4 : ℝ) * hessianSquare function point := by
    have h := matrix_contraction_sq_le (coefficient point - 1) hessian (1 / 6)
      (by norm_num) (by simpa only [Matrix.sub_apply] using hclose)
    norm_num at h
    exact h
  have hidentity : euclideanLaplacian function point =
      -error - principalValue coefficient function point := by
    have hdiagonal : (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (1 : CovariantTensor) first second * hessian first second) =
          euclideanLaplacian function point := by
      simp [hessian, euclideanLaplacian, ← partialD_eq_partialDerivative, Matrix.one_apply]
    dsimp only [error, matrixContraction, principalValue]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hdiagonal]
    dsimp only [hessian]
    ring
  rw [hidentity]
  nlinarith [sq_nonneg (error - principalValue coefficient function point)]

theorem hessian_energy_le_four_principal_energy
    (coefficient : TensorField) (function : SpatialPoint → ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (hsupport : HasCompactSupport function)
    (hcoefficient : ContinuousOn coefficient (tsupport function))
    (hclose : ∀ point ∈ tsupport function, ∀ first second,
      |coefficient point first second - (1 : CovariantTensor) first second| ≤ 1 / 6) :
    (∫ point, hessianSquare function point) ≤
      4 * ∫ point, (principalValue coefficient function point) ^ 2 := by
  have hzero (point : SpatialPoint) (hpoint : point ∉ tsupport function)
      (first second : SpatialIndex) : partialD first (partialD second function) point = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hpoint (tsupport_partialD_subset second function
        (tsupport_partialD_subset first (partialD second function) h))
  have hsecond (first second : SpatialIndex) :
      Continuous (partialD first (partialD second function)) :=
    (contDiff_partialD (contDiff_partialD hsmooth second) first).continuous
  have hhessian : Integrable (hessianSquare function) := by
    apply integrable_finsetSum
    intro first _
    apply integrable_finsetSum
    intro second _
    have hcont := contDiff_partialD (contDiff_partialD hsmooth second) first
    have hcompact := hasCompactSupport_partialD
      (hasCompactSupport_partialD hsupport second) first
    simpa only [pow_two] using integrable_product hcont hcont hcompact
  have hlaplacian : Integrable (fun point => (euclideanLaplacian function point) ^ 2) := by
    have hcontinuous : Continuous (euclideanLaplacian function) :=
      continuous_finsetSum _ fun index _ => hsecond index index
    apply integrable_of_tsupport_subset_compact _ (tsupport function) hsupport
      (hcontinuous.pow 2).continuousOn
    intro point hpoint
    by_contra houtside
    have : euclideanLaplacian function point = 0 := by
      simp only [euclideanLaplacian, ← partialD_eq_partialDerivative,
        hzero point houtside, Finset.sum_const_zero]
    apply hpoint
    change (euclideanLaplacian function point) ^ 2 = 0
    rw [this, zero_pow two_ne_zero]
  have hprincipal : ContinuousOn (principalValue coefficient function) (tsupport function) := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro first _
    apply continuousOn_finsetSum
    intro second _
    exact (((tensorEntryMap first second).continuous.comp_continuousOn hcoefficient).mul
      (hsecond first second).continuousOn)
  have hprincipalSquare : Integrable (fun point => (principalValue coefficient function point) ^ 2) := by
    apply integrable_of_tsupport_subset_compact _ (tsupport function) hsupport (hprincipal.pow 2)
    intro point hpoint
    by_contra houtside
    have : principalValue coefficient function point = 0 := by
      simp only [principalValue, hzero point houtside, mul_zero, Finset.sum_const_zero, neg_zero]
    apply hpoint
    change (principalValue coefficient function point) ^ 2 = 0
    rw [this, zero_pow two_ne_zero]
  have hpointwise (point : SpatialPoint) :
      (euclideanLaplacian function point) ^ 2 ≤ (1 / 2 : ℝ) * hessianSquare function point +
        2 * (principalValue coefficient function point) ^ 2 := by
    by_cases hpoint : point ∈ tsupport function
    · exact laplacian_sq_le_half_hessian_add_principal coefficient function point (hclose point hpoint)
    · simp only [euclideanLaplacian, ← partialD_eq_partialDerivative, hessianSquare,
        principalValue, hzero point hpoint, zero_pow two_ne_zero, mul_zero,
        Finset.sum_const_zero, neg_zero, add_zero, le_refl]
  have hintegral := integral_mono hlaplacian
    ((hhessian.const_mul (1 / 2 : ℝ)).add (hprincipalSquare.const_mul 2)) hpointwise
  change (∫ point, (euclideanLaplacian function point) ^ 2) ≤
    ∫ point, (1 / 2 : ℝ) * hessianSquare function point +
      2 * (principalValue coefficient function point) ^ 2 at hintegral
  rw [integral_add (hhessian.const_mul (1 / 2 : ℝ)) (hprincipalSquare.const_mul 2),
    integral_const_mul, integral_const_mul,
    ← hessian_energy_eq_laplacian_energy hsmooth hsupport] at hintegral
  linarith

end

end JSPPenrose.CompactFlatHessian
