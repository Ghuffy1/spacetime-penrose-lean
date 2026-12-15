module

public import JSPPenrose.PositiveCoefficientNormalization
public import Mathlib.Topology.MetricSpace.Holder

/-!
Quantitative bounds for the coefficient and vector source in the fixed
affine normalizing chart. The estimates retain the original Hölder
exponent and give the matrix bounds used by the weak excess step.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Metric Set
open scoped Topology RealInnerProductSpace Matrix NNReal

variable {dimension : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin dimension)

def linearAffineCoefficient (linear : V ≃L[ℝ] V) (center : V)
    (coefficient : V → V →L[ℝ] V) (point : V) : V →L[ℝ] V :=
  (linear.symm : V →L[ℝ] V).comp
    ((coefficient (linear point + center)).comp (linear.symm : V →L[ℝ] V).adjoint)

def linearAffineVectorSource (linear : V ≃L[ℝ] V) (center : V)
    (source : V → V) (point : V) : V :=
  linear.symm (source (linear point + center))

theorem linearAffineCoefficient_isSymmetric
    (linear : V ≃L[ℝ] V) (center : V) (coefficient : V → V →L[ℝ] V) (point : V)
    (hsymmetric : (coefficient (linear point + center) : V →ₗ[ℝ] V).IsSymmetric) :
    (linearAffineCoefficient linear center coefficient point : V →ₗ[ℝ] V).IsSymmetric := by
  have hself : IsSelfAdjoint (linearAffineCoefficient linear center coefficient point) := by
    simpa only [linearAffineCoefficient, ContinuousLinearMap.comp_assoc] using
      hsymmetric.isSelfAdjoint.conj_adjoint (linear.symm : V →L[ℝ] V)
  exact hself.isSymmetric

private theorem matrix_entry_le_operator_norm (operator : V →L[ℝ] V)
    (row column : Fin dimension) :
    |(Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm operator row column| ≤
      ‖operator‖ := by
  let matrix := (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm operator
  have hmap : (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix = operator :=
    (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).apply_symm_apply operator
  have hentry : (operator (EuclideanSpace.single column 1)) row = matrix row column := by
    rw [← hmap]
    change (matrix *ᵥ Pi.single column 1) row = matrix row column
    simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  calc
    _ = ‖(operator (EuclideanSpace.single column 1)) row‖ := by
      rw [hentry, Real.norm_eq_abs]
    _ ≤ ‖operator (EuclideanSpace.single column 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖operator‖ * ‖EuclideanSpace.single column (1 : ℝ)‖ := operator.le_opNorm _
    _ = ‖operator‖ := by
      simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

theorem coefficient_bounds_of_near_identity (operator : V →L[ℝ] V)
    (hnear : ‖operator - ContinuousLinearMap.id ℝ V‖ ≤ (1 / 6 : ℝ)) :
    (∀ vector : V, (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤ inner ℝ (operator vector) vector) ∧
      ‖operator‖ ≤ 2 ∧
      (∀ row column,
        |(Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm operator row column| ≤ 2) ∧
      (∀ row column,
        |((Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm operator -
          (1 : Matrix (Fin dimension) (Fin dimension) ℝ)) row column| ≤ (1 / 6 : ℝ)) := by
  have hnorm : ‖operator‖ ≤ 2 := calc
    ‖operator‖ = ‖(operator - ContinuousLinearMap.id ℝ V) + ContinuousLinearMap.id ℝ V‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖operator - ContinuousLinearMap.id ℝ V‖ + ‖ContinuousLinearMap.id ℝ V‖ := norm_add_le _ _
    _ ≤ (1 / 6 : ℝ) + 1 := add_le_add hnear ContinuousLinearMap.norm_id_le
    _ ≤ 2 := by norm_num
  refine ⟨?_, hnorm, fun row column => (matrix_entry_le_operator_norm operator row column).trans hnorm,
    ?_⟩
  · intro vector
    have herror : |inner ℝ ((operator - ContinuousLinearMap.id ℝ V) vector) vector| ≤
        (1 / 6 : ℝ) * ‖vector‖ ^ 2 := calc
      _ ≤ ‖(operator - ContinuousLinearMap.id ℝ V) vector‖ * ‖vector‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖operator - ContinuousLinearMap.id ℝ V‖ * ‖vector‖) * ‖vector‖ :=
        mul_le_mul_of_nonneg_right ((operator - ContinuousLinearMap.id ℝ V).le_opNorm vector)
          (norm_nonneg vector)
      _ = ‖operator - ContinuousLinearMap.id ℝ V‖ * ‖vector‖ ^ 2 := by ring
      _ ≤ (1 / 6 : ℝ) * ‖vector‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hnear (sq_nonneg _)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_self_eq_norm_sq] at herror
    nlinarith [(abs_le.mp herror).1, sq_nonneg ‖vector‖]
  · intro row column
    have hentry := (matrix_entry_le_operator_norm
      (operator - ContinuousLinearMap.id ℝ V) row column).trans hnear
    change |(Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm
      (operator - (1 : V →L[ℝ] V)) row column| ≤ (1 / 6 : ℝ) at hentry
    simpa only [map_sub, map_one] using hentry

theorem linearAffine_holder_bounds
    (linear : V ≃L[ℝ] V) (center : V) (region : Set V)
    (coefficient : V → V →L[ℝ] V) (source : V → V)
    (coefficientConstant sourceConstant exponent : ℝ≥0)
    (hcoefficient : HolderOnWith coefficientConstant exponent coefficient
      ((fun point => linear point + center) '' region))
    (hsource : HolderOnWith sourceConstant exponent source
      ((fun point => linear point + center) '' region)) :
    HolderOnWith
      (‖(linear.symm : V →L[ℝ] V)‖₊ ^ 2 * coefficientConstant *
        ‖(linear : V →L[ℝ] V)‖₊ ^ (exponent : ℝ)) exponent
      (linearAffineCoefficient linear center coefficient) region ∧
    HolderOnWith
      (‖(linear.symm : V →L[ℝ] V)‖₊ * sourceConstant *
        ‖(linear : V →L[ℝ] V)‖₊ ^ (exponent : ℝ)) exponent
      (linearAffineVectorSource linear center source) region := by
  let inverse : V →L[ℝ] V := linear.symm
  let transform : V → V := fun point => linear point + center
  let conjugate : (V →L[ℝ] V) → (V →L[ℝ] V) := fun operator =>
    inverse.comp (operator.comp inverse.adjoint)
  have htransform : LipschitzWith ‖(linear : V →L[ℝ] V)‖₊ transform := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [transform, dist_eq_norm, add_sub_add_right_eq_sub, coe_nnNorm, ContinuousLinearEquiv.coe_coe] using
      (linear : V →L[ℝ] V).dist_le_opNorm first second
  have hconjugate : LipschitzWith (‖inverse‖₊ ^ 2) conjugate := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    have hdifference : conjugate first - conjugate second =
        inverse.comp ((first - second).comp inverse.adjoint) := by
      simp only [conjugate, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    calc
      dist (conjugate first) (conjugate second) =
          ‖inverse.comp ((first - second).comp inverse.adjoint)‖ := by
        rw [dist_eq_norm, hdifference]
      _ ≤ ‖inverse‖ * ‖(first - second).comp inverse.adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖inverse‖ * (‖first - second‖ * ‖inverse.adjoint‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg inverse)
      _ = (‖inverse‖₊ ^ 2 : ℝ≥0) * dist first second := by
        rw [LinearIsometryEquiv.norm_map]
        simp only [NNReal.coe_pow, coe_nnNorm, dist_eq_norm]
        ring
  have hcoefficientPull : HolderOnWith
      (coefficientConstant * ‖(linear : V →L[ℝ] V)‖₊ ^ (exponent : ℝ)) exponent
      (coefficient ∘ transform) region := by
    simpa only [mul_one] using hcoefficient.comp
      (htransform.holderWith.holderOnWith region) (fun point hpoint => ⟨point, hpoint, rfl⟩)
  have hsourcePull : HolderOnWith
      (sourceConstant * ‖(linear : V →L[ℝ] V)‖₊ ^ (exponent : ℝ)) exponent
      (source ∘ transform) region := by
    simpa only [mul_one] using hsource.comp
      (htransform.holderWith.holderOnWith region) (fun point hpoint => ⟨point, hpoint, rfl⟩)
  constructor
  · change HolderOnWith _ _ (conjugate ∘ (coefficient ∘ transform)) region
    simpa only [linearAffineCoefficient, inverse, transform, conjugate,
      Function.comp_def, NNReal.coe_one, NNReal.rpow_one, one_mul, mul_assoc] using
      hconjugate.holderWith.comp_holderOnWith hcoefficientPull
  · change HolderOnWith _ _ ((inverse : V → V) ∘ (source ∘ transform)) region
    simpa only [linearAffineVectorSource, inverse, transform,
      Function.comp_def, NNReal.coe_one, NNReal.rpow_one, one_mul, mul_assoc] using
      inverse.lipschitzWith.holderWith.comp_holderOnWith hsourcePull

theorem exists_normalized_coefficient_bounds
    (coefficient : V → V →L[ℝ] V) (center : V) (domain : Set V)
    (hdomain : IsOpen domain) (hcenter : center ∈ domain)
    (hcontinuous : ContinuousAt coefficient center)
    (hsymmetric : ∀ point ∈ domain, (coefficient point : V →ₗ[ℝ] V).IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector : V,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient center vector) vector) :
    ∃ (linear : V ≃L[ℝ] V) (radius : ℝ), 0 < radius ∧
      (linear : V →ₗ[ℝ] V).IsSymmetric ∧
      (linear : V →L[ℝ] V).comp (linear : V →L[ℝ] V) = coefficient center ∧
      ∀ point ∈ ball (0 : V) radius,
        linear point + center ∈ domain ∧
        (linearAffineCoefficient linear center coefficient point : V →ₗ[ℝ] V).IsSymmetric ∧
        ‖linearAffineCoefficient linear center coefficient point - ContinuousLinearMap.id ℝ V‖ ≤
          (1 / 6 : ℝ) ∧
        (∀ vector : V, (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
          inner ℝ (linearAffineCoefficient linear center coefficient point vector) vector) ∧
        ‖linearAffineCoefficient linear center coefficient point‖ ≤ 2 ∧
        (∀ row column,
          |(Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm
            (linearAffineCoefficient linear center coefficient point) row column| ≤ 2) ∧
        (∀ row column,
          |((Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)).symm
            (linearAffineCoefficient linear center coefficient point) -
              (1 : Matrix (Fin dimension) (Fin dimension) ℝ)) row column| ≤ (1 / 6 : ℝ)) := by
  obtain ⟨linear, hlinear, hsquare, _hidentity, hnear⟩ :=
    exists_positive_coefficient_normalization coefficient center hcontinuous
      (hsymmetric center hcenter) ellipticity hellipticity hcoercive
  obtain ⟨nearRadius, hnearRadius, hnearBound⟩ := hnear (1 / 6) (by norm_num)
  have haffine : ContinuousAt (fun point => linear point + center) (0 : V) := by fun_prop
  have htarget : domain ∈ 𝓝 ((fun point => linear point + center) (0 : V)) := by
    simpa only [map_zero, zero_add] using hdomain.mem_nhds hcenter
  obtain ⟨domainRadius, hdomainRadius, hinside⟩ :=
    Metric.mem_nhds_iff.mp (haffine.preimage_mem_nhds htarget)
  let radius := min nearRadius domainRadius
  refine ⟨linear, radius, lt_min hnearRadius hdomainRadius, hlinear, hsquare, ?_⟩
  intro point hpoint
  have hnearPoint := hnearBound point (ball_subset_ball (min_le_left _ _) hpoint)
  have hdomainPoint : linear point + center ∈ domain :=
    hinside (ball_subset_ball (min_le_right _ _) hpoint)
  exact ⟨hdomainPoint, linearAffineCoefficient_isSymmetric linear center coefficient point
    (hsymmetric _ hdomainPoint), hnearPoint,
    coefficient_bounds_of_near_identity (linearAffineCoefficient linear center coefficient point) hnearPoint⟩

end

end JSPPenrose.NonlinearEvans
