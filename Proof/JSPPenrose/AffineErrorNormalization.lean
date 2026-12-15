module

public import JSPPenrose.AxialPrincipalRotation
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! The actual normalized error of a smooth scalar relative to an affine function. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open CompactFlatHessian EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped BigOperators

def normalizedAffineError (function : SpatialPoint → ℝ)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant scale : ℝ) : SpatialPoint → ℝ :=
  fun point => scale⁻¹ * (function point - (linear point + constant))

theorem normalizedAffineError_smooth
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant scale : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (normalizedAffineError function linear constant scale) :=
  contDiff_const.mul (hfunction.sub (linear.contDiff.add contDiff_const))

theorem normalizedAffineError_fderiv
    (function : SpatialPoint → ℝ) (hfunction : Differentiable ℝ function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant scale : ℝ) (point : SpatialPoint) :
    fderiv ℝ (normalizedAffineError function linear constant scale) point =
      scale⁻¹ • (fderiv ℝ function point - linear) := by
  have haffine : HasFDerivAt (fun other : SpatialPoint => linear other + constant) linear point :=
    linear.hasFDerivAt.add_const constant
  have hsub := (hfunction point).hasFDerivAt.sub haffine
  change fderiv ℝ (scale⁻¹ • (function - (fun other => linear other + constant))) point = _
  exact (hsub.const_smul scale⁻¹).fderiv

theorem normalizedAffineError_gradient_reconstruction
    (function : SpatialPoint → ℝ) (hfunction : Differentiable ℝ function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ) {scale : ℝ} (hscale : scale ≠ 0)
    (point : SpatialPoint) :
    gradient function point = (InnerProductSpace.toDual ℝ SpatialPoint).symm linear +
      scale • gradient (normalizedAffineError function linear constant scale) point := by
  unfold gradient
  rw [normalizedAffineError_fderiv function hfunction]
  rw [map_smul, map_sub, smul_smul, mul_inv_cancel₀ hscale, one_smul]
  abel

theorem second_partial_sub_affine_smooth
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant : ℝ) (point : SpatialPoint)
    (row column : SpatialIndex) :
    partialD row (partialD column (fun other => function other - (linear other + constant))) point =
      partialD row (partialD column function) point := by
  have hfirst : partialD column (fun other => function other - (linear other + constant)) =
      fun other => partialD column function other - linear (spatialDirection column) := by
    funext other
    have haffine : HasFDerivAt (fun value : SpatialPoint => linear value + constant) linear other :=
      linear.hasFDerivAt.add_const constant
    have hderivative := (hfunction.differentiable (by simp) other).hasFDerivAt.sub haffine
    change fderiv ℝ (fun value => function value - (linear value + constant)) other
      (spatialDirection column) = _
    change (fderiv ℝ (function - (fun value => linear value + constant)) other) _ = _
    rw [hderivative.fderiv, sub_apply]
    rfl
  rw [hfirst]
  simp only [partialD, fderiv_sub_const]
  rfl

theorem normalizedAffineError_second_partial
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant scale : ℝ) (point : SpatialPoint)
    (row column : SpatialIndex) :
    partialD row (partialD column (normalizedAffineError function linear constant scale)) point =
      scale⁻¹ * partialD row (partialD column function) point := by
  let error := fun other => function other - (linear other + constant)
  have herror : ContDiff ℝ (⊤ : ℕ∞) error := hfunction.sub (linear.contDiff.add contDiff_const)
  have hfirst := partialD_const_smul (herror.differentiable (by simp)) scale⁻¹ column
  have hsecond := partialD_const_smul
    ((contDiff_partialD herror column).differentiable (by simp)) scale⁻¹ row
  change partialD row (partialD column (scale⁻¹ • error)) point = _
  rw [hfirst, hsecond]
  simpa only [Pi.smul_apply, smul_eq_mul, error] using
    congrArg (fun value : ℝ => scale⁻¹ * value)
      (second_partial_sub_affine_smooth function hfunction linear constant point row column)

theorem normalizedAffineError_principal
    (coefficient : TensorField) (function : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (linear : SpatialPoint →L[ℝ] ℝ) (constant scale : ℝ) (point : SpatialPoint) :
    principalValue coefficient (normalizedAffineError function linear constant scale) point =
      scale⁻¹ * principalValue coefficient function point := by
  simp only [principalValue, normalizedAffineError_second_partial function hfunction]
  simp_rw [show ∀ row column, coefficient point row column *
      (scale⁻¹ * partialD row (partialD column function) point) =
      scale⁻¹ * (coefficient point row column * partialD row (partialD column function) point) by
        intros; ring, ← Finset.mul_sum]
  ring

theorem normalizedAffineError_value_bound
    (function : SpatialPoint → ℝ) (linear : SpatialPoint →L[ℝ] ℝ)
    (constant : ℝ) {scale : ℝ} (hscale : 0 < scale) (point : SpatialPoint)
    (herror : |function point - (linear point + constant)| ≤ scale) :
    |normalizedAffineError function linear constant scale point| ≤ 1 := by
  rw [normalizedAffineError, abs_mul, abs_of_pos (inv_pos.mpr hscale)]
  exact (mul_le_mul_of_nonneg_left herror (inv_nonneg.mpr hscale.le)).trans_eq
    (inv_mul_cancel₀ hscale.ne')

end JSPPenrose
