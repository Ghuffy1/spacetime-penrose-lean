/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The matrix-to-operator trace calculations adapt ClassicalMaximum.lean from
EllipticPDE commit c47acceaf985f59e1cf3257ffea077a73ea99dae.
The coordinate Laplacian correspondence and compact ellipticity results
connect those calculations to the JSP initial-data definitions.
-/

module

public import JSPPenrose.EllipticMixedBoundary
public import JSPPenrose.LaplacianEuclideanComparison
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
The elliptic operator used by the maximum principle is the negative of
the geometric coordinate Laplacian, with its connection terms included
in the drift. Positive-definite smooth metrics give uniform ellipticity
on every nonempty compact coordinate region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped BigOperators RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace Elliptic

abbrev matrixCLM (matrix : CovariantTensor) : SpatialPoint →L[ℝ] SpatialPoint :=
  Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ) matrix

theorem matrixCLM_apply (matrix : CovariantTensor) (vector : SpatialPoint) (i : SpatialIndex) :
    matrixCLM matrix vector i = ∑ j, matrix i j * vector j := rfl

theorem matrixCLM_single (matrix : CovariantTensor) (i : SpatialIndex) :
    matrixCLM matrix (spatialDirection i) =
      ∑ j, matrix j i • spatialDirection j := by
  ext k
  simp [matrixCLM_apply, spatialDirection, Finset.sum_apply, PiLp.single_apply, Pi.single_apply]

theorem traceHessian_matrixCLM (matrix : CovariantTensor) (function : SpatialPoint → ℝ)
    (point : SpatialPoint) :
    traceHessian (matrixCLM matrix) function point =
      ∑ i, ∑ j, matrix i j *
        fderiv ℝ (fderiv ℝ function) point (spatialDirection i) (spatialDirection j) := by
  rw [traceHessian_eq_sum (EuclideanSpace.basisFun SpatialIndex ℝ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fderiv ℝ function) point (matrixCLM matrix (spatialDirection i))
    (spatialDirection i) = _
  simp only [matrixCLM_single,
    map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

theorem secondPartial_eq_fderiv_fderiv {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hsmooth : ContDiffAt ℝ 2 function point) (i j : SpatialIndex) :
    partialDerivative i (partialDerivative j function) point =
      fderiv ℝ (fderiv ℝ function) point (spatialDirection i) (spatialDirection j) := by
  have hdifferentiable : DifferentiableAt ℝ (fderiv ℝ function) point :=
    (hsmooth.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  unfold partialDerivative
  rw [fderiv_clm_apply hdifferentiable (differentiableAt_const _)]
  simp

theorem fderiv_eq_sum_partial (function : SpatialPoint → ℝ) (point vector : SpatialPoint) :
    fderiv ℝ function point vector = ∑ i, vector i * partialDerivative i function point := by
  have hvector : vector = ∑ i, vector i • spatialDirection i := by
    ext k
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvector]
  simp [partialDerivative, map_sum, map_smul, smul_eq_mul]

theorem exists_uniformlyElliptic_on_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (coefficient : E → E →L[ℝ] E)
    (region : Set E) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hcontinuous : ContinuousOn coefficient region)
    (hsymmetric : ∀ point ∈ region, (coefficient point : E →ₗ[ℝ] E).IsSymmetric)
    (hpositive : ∀ point ∈ region, ∀ vector : E, vector ≠ 0 →
      0 < ⟪coefficient point vector, vector⟫) :
    ∃ constant > 0, IsUniformlyElliptic coefficient region constant := by
  let quadratic : E × E → ℝ :=
    fun pair => ⟪coefficient pair.1 pair.2, pair.2⟫
  have hfirst : ContinuousOn (fun pair : E × E => coefficient pair.1)
      (region ×ˢ sphere (0 : E) 1) :=
    hcontinuous.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hquadratic : ContinuousOn quadratic (region ×ˢ sphere (0 : E) 1) :=
    (hfirst.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hnonemptyProduct : (region ×ˢ sphere (0 : E) 1).Nonempty :=
    hnonempty.prod (NormedSpace.sphere_nonempty.mpr (by norm_num))
  obtain ⟨minimum, hminimum, hminimal⟩ :=
    (hcompact.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
      hnonemptyProduct hquadratic
  have hminimumNorm : ‖minimum.2‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hminimum.2
  have hminimumNonzero : minimum.2 ≠ 0 := by
    intro hzero
    simp [hzero] at hminimumNorm
  have hconstant : 0 < quadratic minimum :=
    hpositive minimum.1 hminimum.1 minimum.2 hminimumNonzero
  refine ⟨quadratic minimum, hconstant, hconstant, hsymmetric, ?_⟩
  intro point hpoint vector
  by_cases hzero : vector = 0
  · simp [hzero]
  have hnorm : 0 < ‖vector‖ := norm_pos_iff.mpr hzero
  let unit : E := ‖vector‖⁻¹ • vector
  have hunit : unit ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hzero
  have hbound : quadratic minimum ≤ ⟪coefficient point unit, unit⟫ := by
    change quadratic minimum ≤ quadratic (point, unit)
    exact hminimal ⟨hpoint, hunit⟩
  have hvector : vector = ‖vector‖ • unit := by
    simp only [unit, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
  calc
    quadratic minimum * ‖vector‖ ^ 2 ≤ ⟪coefficient point unit, unit⟫ * ‖vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = ⟪coefficient point (‖vector‖ • unit), ‖vector‖ • unit⟫ := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = ⟪coefficient point vector, vector⟫ := by rw [← hvector]

end Elliptic

def coordinatePrincipal (metric : TensorField) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  Elliptic.matrixCLM ((metric point)⁻¹)

def coordinateLaplacianDrift (metric : TensorField) (point : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun a => ∑ i, ∑ j,
    (metric point)⁻¹ i j * coordinateChristoffel metric point a i j)

theorem coordinateLaplacian_eq_ellipticOperator (metric : TensorField)
    (drift : SpatialPoint → SpatialPoint) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hsmooth : ContDiffAt ℝ 2 function point) :
    Elliptic.nondivOperator (coordinatePrincipal metric)
        (fun other => coordinateLaplacianDrift metric other - drift other)
        (fun _ => 0) function point =
      -coordinateLaplacian metric function point - fderiv ℝ function point (drift point) := by
  rw [Elliptic.nondivOperator, coordinatePrincipal, Elliptic.traceHessian_matrixCLM]
  simp_rw [← Elliptic.secondPartial_eq_fderiv_fderiv hsmooth]
  rw [map_sub, Elliptic.fderiv_eq_sum_partial function point (coordinateLaplacianDrift metric point)]
  simp only [coordinateLaplacianDrift, coordinateLaplacian,
    tensorTrace, coordinateHessian, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul, zero_mul, add_zero]
  have hsum : (∑ a, ∑ i, ∑ j, (metric point)⁻¹ i j *
      coordinateChristoffel metric point a i j * partialDerivative a function point) =
      ∑ i, ∑ j, ∑ a, (metric point)⁻¹ i j *
        coordinateChristoffel metric point a i j * partialDerivative a function point := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  simp_rw [mul_assoc] at hsum ⊢
  rw [hsum]
  ring

theorem coordinatePrincipal_positive {metric : TensorField} {point : SpatialPoint}
    (hmetric : (metric point).PosDef) (vector : SpatialPoint) (hnonzero : vector ≠ 0) :
    0 < ⟪coordinatePrincipal metric point vector, vector⟫ := by
  rw [real_inner_comm, coordinatePrincipal, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
  apply (Matrix.posDef_inv_iff.mpr hmetric).dotProduct_mulVec_pos
  intro hzero
  apply hnonzero
  ext i
  exact congrFun hzero i

theorem coordinatePrincipal_symmetric {metric : TensorField} {point : SpatialPoint}
    (hmetric : (metric point).PosDef) :
    (coordinatePrincipal metric point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.posDef_inv_iff.mpr hmetric).isHermitian

theorem coordinatePrincipal_uniformlyElliptic_on_compact
    (metric : TensorField) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ ∞ metric point)
    (hpositive : ∀ point ∈ region, (metric point).PosDef) :
    ∃ constant > 0, Elliptic.IsUniformlyElliptic (coordinatePrincipal metric) region constant := by
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) region := by
    intro point hpoint
    exact (contDiffAt_tensor_inverse (hsmooth point hpoint)
      (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor →
      SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact Elliptic.exists_uniformlyElliptic_on_compact (coordinatePrincipal metric) region
    hcompact hnonempty (hlinear.comp_continuousOn hinverse)
    (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
    (fun point hpoint vector hvector => coordinatePrincipal_positive (hpositive point hpoint)
      vector hvector)

end

end JSPPenrose
