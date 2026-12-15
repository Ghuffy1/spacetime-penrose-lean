module

public import JSPPenrose.CoupledViscousMatrixVariation
public import JSPPenrose.AxialSchurContact
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
An aligned positive two-point maximum is incompatible with the actual
viscosity-normalized profile principal equations once the logarithmic concavity dominates
the coefficient variation and the stated normalized source bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped ContDiff Topology RealInnerProductSpace Matrix Matrix.Norms.Elementwise

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem positive_of_lower (matrix : AxialSchur.Matrix3) (lower : ℝ) (hlower : 0 < lower)
    (hsymmetric : matrix.IsHermitian)
    (hbound : ∀ vector : AxialSchur.Vector3,
      lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (matrix *ᵥ vector)) : matrix.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hsymmetric
  intro vector hvector
  have hnorm : 0 < vector ⬝ᵥ vector := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hvector
  simpa only [star_trivial] using (mul_pos hlower hnorm).trans_le (hbound vector)

private theorem inverse_upper_of_lower (matrix : AxialSchur.Matrix3) (hmatrix : matrix.PosDef)
    (lower : ℝ) (hlower : 0 < lower)
    (hbound : ∀ vector : AxialSchur.Vector3,
      lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (matrix *ᵥ vector))
    (vector : AxialSchur.Vector3) :
    vector ⬝ᵥ (matrix⁻¹ *ᵥ vector) ≤ lower⁻¹ * (vector ⬝ᵥ vector) := by
  letI := hmatrix.isUnit.invertible
  let inverseVector := matrix⁻¹ *ᵥ vector
  by_cases hzero : vector = 0
  · simp [hzero]
  have hsolve : matrix *ᵥ inverseVector = vector := by
    dsimp only [inverseVector]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hinverse : 0 < vector ⬝ᵥ inverseVector := by
    simpa only [star_trivial, inverseVector] using (Matrix.posDef_inv_iff.mpr hmatrix).dotProduct_mulVec_pos hzero
  have hlowerInverse := hbound inverseVector
  rw [hsolve, dotProduct_comm inverseVector vector] at hlowerInverse
  have hcauchy : (vector ⬝ᵥ inverseVector) ^ 2 ≤
      (vector ⬝ᵥ vector) * (inverseVector ⬝ᵥ inverseVector) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ vector inverseVector
  have hscaled := mul_le_mul_of_nonneg_left hcauchy hlower.le
  have hother := mul_le_mul_of_nonneg_left hlowerInverse
    (show 0 ≤ vector ⬝ᵥ vector by simpa only [star_trivial] using dotProduct_star_self_nonneg vector)
  have hcancel : (lower * (vector ⬝ᵥ inverseVector)) * (vector ⬝ᵥ inverseVector) ≤
      (vector ⬝ᵥ vector) * (vector ⬝ᵥ inverseVector) := by nlinarith only [hscaled, hother]
  have hfinal := (mul_le_mul_iff_left₀ hinverse).mp hcancel
  calc
    _ = lower⁻¹ * (lower * (vector ⬝ᵥ inverseVector)) := by field_simp [hlower.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (inv_nonneg.mpr hlower.le)

theorem exists_viscous_aligned_contact_contradiction_constant
    (scale : ℝ) (hscale : 0 < scale) (lower upper : ℝ)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) :
    ∃ variationConstant : ℝ, 0 < variationConstant ∧
      ∀ viscosity : ℝ, 0 ≤ viscosity → ∀ f : E → ℝ, ∀ psi : ℝ → ℝ, ∀ x y : E,
      x ≠ y → ContDiffAt ℝ 2 f x → ContDiffAt ℝ 2 f y →
      ContDiffAt ℝ 2 psi ‖x - y‖ →
      IsLocalMax (fun pair : E × E => f pair.1 - f pair.2 - psi ‖pair.1 - pair.2‖) (x, y) →
      ‖x - y‖⁻¹ • (x - y) = WithLp.toLp 2 (![1, 0, 0] : AxialSchur.Vector3) →
      ∀ first second : AxialSchur.Matrix3, ∀ value value' : ℝ,
      first.IsHermitian → second.IsHermitian →
      (∀ vector : AxialSchur.Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (first *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (first *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (second *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (second *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      ∀ c sourceBound coefficientBound k delta sourceFirst sourceSecond : ℝ,
      0 < c → 0 ≤ sourceBound → 0 ≤ coefficientBound → 0 < k → 0 < delta →
      1 ≤ deriv psi ‖x - y‖ → ‖x - y‖ ≤ delta →
      fderiv ℝ (fderiv ℝ psi) ‖x - y‖ 1 1 = -k * (deriv psi ‖x - y‖) ^ 2 →
      ‖first - second‖ + |value - value'| ≤ coefficientBound * ‖x - y‖ →
      let covector : AxialSchur.Vector3 := deriv psi ‖x - y‖ • Pi.single 0 1
      let firstWeight := profileMatrixViscousAxial scale hscale first value covector viscosity
      let secondWeight := profileMatrixViscousAxial scale hscale second value' covector viscosity
      c ≤ (lower * profileMatrixAxial scale hscale first value covector) * (1 + deriv psi ‖x - y‖) →
      c ≤ (lower * profileMatrixAxial scale hscale second value' covector) * (1 + deriv psi ‖x - y‖) →
      AxialSchur.coordinateContraction (AxialSchur.modifiedMatrix first firstWeight)
        (fderiv ℝ (fderiv ℝ f) x) = sourceFirst →
      AxialSchur.coordinateContraction (AxialSchur.modifiedMatrix second secondWeight)
        (fderiv ℝ (fderiv ℝ f) y) = sourceSecond →
      |sourceFirst| ≤ sourceBound * (1 + deriv psi ‖x - y‖) →
      |sourceSecond| ≤ sourceBound * (1 + deriv psi ‖x - y‖) →
      variationConstant * coefficientBound ^ 2 * delta + 4 * sourceBound < c * k → False := by
  obtain ⟨factorConstant, hfactorPositive, hfactor⟩ :=
    exists_profile_viscous_columns_uniform_bound scale hscale lower upper hlower hupper
  refine ⟨2 * factorConstant ^ 2, by positivity, ?_⟩
  intro viscosity hviscosity f psi x y hne hfx hfy hpsi hmaximum haligned first second value value'
    hfirstSymmetric hsecondSymmetric hfirstLower hfirstUpper hsecondLower hsecondUpper
    c sourceBound coefficientBound k delta sourceFirst sourceSecond
    hc hsourceBound hcoefficientBound hk hdelta hq hrdelta hlogarithmic hvariation
    covector firstWeight secondWeight hfirstRadial hsecondRadial
    hfirstEquation hsecondEquation hfirstSource hsecondSource hdominance
  let q := deriv psi ‖x - y‖
  let r := ‖x - y‖
  let firstMatrix := AxialSchur.modifiedMatrix first firstWeight
  let secondMatrix := AxialSchur.modifiedMatrix second secondWeight
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hqPositive : 0 < q := zero_lt_one.trans_le hq
  have hfirstNorm : 0 ≤ covector ⬝ᵥ (first *ᵥ covector) :=
    (mul_nonneg hlower.le (by simpa only [star_trivial] using dotProduct_star_self_nonneg covector)).trans
      (hfirstLower covector)
  have hsecondNorm : 0 ≤ covector ⬝ᵥ (second *ᵥ covector) :=
    (mul_nonneg hlower.le (by simpa only [star_trivial] using dotProduct_star_self_nonneg covector)).trans
      (hsecondLower covector)
  have hfirstBounds : 0 < firstWeight ∧ firstWeight ≤ 1 :=
    profileMatrixViscousAxial_bounds scale hscale first value covector viscosity hfirstNorm hviscosity
  have hsecondBounds : 0 < secondWeight ∧ secondWeight ≤ 1 :=
    profileMatrixViscousAxial_bounds scale hscale second value' covector viscosity hsecondNorm hviscosity
  have hfirstDefinite := positive_of_lower first lower hlower hfirstSymmetric hfirstLower
  have hsecondDefinite := positive_of_lower second lower hlower hsecondSymmetric hsecondLower
  have hfirstModified := AxialSchur.modifiedMatrix_posDef first hfirstDefinite firstWeight hfirstBounds.1 hfirstBounds.2
  have hsecondModified := AxialSchur.modifiedMatrix_posDef second hsecondDefinite secondWeight hsecondBounds.1 hsecondBounds.2
  have hcontact := AxialSchur.joint_contact_contraction_bound f psi x y hne hfx hfy hpsi hmaximum
    haligned firstMatrix secondMatrix hfirstModified hsecondModified k hk.le hqPositive.le hlogarithmic
  have hcolumns := hfactor viscosity hviscosity first second value value' hfirstSymmetric hsecondSymmetric
    hfirstLower hfirstUpper hsecondLower hsecondUpper covector
  have hcolumnBound := hcolumns.trans (mul_le_mul_of_nonneg_left hvariation hfactorPositive.le)
  let firstDistance := ‖WithLp.toLp 2 (AxialSchur.firstColumn firstMatrix) -
    WithLp.toLp 2 (AxialSchur.firstColumn secondMatrix)‖
  let secondDistance := ‖WithLp.toLp 2 (AxialSchur.secondColumn firstMatrix) -
    WithLp.toLp 2 (AxialSchur.secondColumn secondMatrix)‖
  have hfirstDistance : firstDistance ≤ factorConstant * coefficientBound * r :=
    (le_max_left _ _).trans (by simpa only [mul_assoc] using hcolumnBound)
  have hsecondDistance : secondDistance ≤ factorConstant * coefficientBound * r :=
    (le_max_right _ _).trans (by simpa only [mul_assoc] using hcolumnBound)
  have hsum : firstDistance ^ 2 + secondDistance ^ 2 ≤
      2 * factorConstant ^ 2 * coefficientBound ^ 2 * r ^ 2 := by
    have hfirstSq := pow_le_pow_left₀ (norm_nonneg _) hfirstDistance 2
    have hsecondSq := pow_le_pow_left₀ (norm_nonneg _) hsecondDistance 2
    rw [mul_pow, mul_pow] at hfirstSq hsecondSq
    nlinarith only [hfirstSq, hsecondSq]
  have hsourceLower : -2 * sourceBound * (1 + q) ≤ sourceFirst - sourceSecond := by
    have hf := (abs_le.mp hfirstSource).1
    have hs := (abs_le.mp hsecondSource).2
    linarith only [hf, hs]
  have hraw : sourceFirst - sourceSecond ≤
      2 * factorConstant ^ 2 * coefficientBound ^ 2 * q * r -
        k * q ^ 2 * (AxialSchur.axialRemainder firstMatrix + AxialSchur.axialRemainder secondMatrix) := by
    change AxialSchur.coordinateContraction firstMatrix (fderiv ℝ (fderiv ℝ f) x) -
      AxialSchur.coordinateContraction secondMatrix (fderiv ℝ (fderiv ℝ f) y) ≤
        (q / r) * (firstDistance ^ 2 + secondDistance ^ 2) -
          k * q ^ 2 * (AxialSchur.axialRemainder firstMatrix + AxialSchur.axialRemainder secondMatrix) at hcontact
    have hfirstEq : AxialSchur.coordinateContraction firstMatrix (fderiv ℝ (fderiv ℝ f) x) = sourceFirst := hfirstEquation
    have hsecondEq : AxialSchur.coordinateContraction secondMatrix (fderiv ℝ (fderiv ℝ f) y) = sourceSecond := hsecondEquation
    rw [hfirstEq, hsecondEq] at hcontact
    have hweighted := mul_le_mul_of_nonneg_left hsum (div_nonneg hqPositive.le hr.le)
    have halgebra : (q / r) * (2 * factorConstant ^ 2 * coefficientBound ^ 2 * r ^ 2) =
        2 * factorConstant ^ 2 * coefficientBound ^ 2 * q * r := by
      field_simp [hr.ne'] <;> ring
    rw [halgebra] at hweighted
    exact hcontact.trans (sub_le_sub_right hweighted _)
  have hfirstRemainder : lower * firstWeight ≤ AxialSchur.axialRemainder firstMatrix := by
    have hinverse : ∀ vector : AxialSchur.Vector3,
        vector ⬝ᵥ (first⁻¹ *ᵥ vector) ≤ lower⁻¹ * (vector ⬝ᵥ vector) :=
      inverse_upper_of_lower first hfirstDefinite lower hlower hfirstLower
    have h := AxialSchur.modified_axialRemainder_lower first hfirstDefinite firstWeight
      lower⁻¹ hfirstBounds.1 hfirstBounds.2 (inv_pos.mpr hlower) hinverse
    simpa [firstMatrix, mul_comm] using h
  have hsecondRemainder : lower * secondWeight ≤ AxialSchur.axialRemainder secondMatrix := by
    have hinverse : ∀ vector : AxialSchur.Vector3,
        vector ⬝ᵥ (second⁻¹ *ᵥ vector) ≤ lower⁻¹ * (vector ⬝ᵥ vector) :=
      inverse_upper_of_lower second hsecondDefinite lower hlower hsecondLower
    have h := AxialSchur.modified_axialRemainder_lower second hsecondDefinite secondWeight
      lower⁻¹ hsecondBounds.1 hsecondBounds.2 (inv_pos.mpr hlower) hinverse
    simpa [secondMatrix, mul_comm] using h
  have hradial : c * q ≤
      (AxialSchur.axialRemainder firstMatrix + AxialSchur.axialRemainder secondMatrix) * q ^ 2 := by
    have hfirst := mul_le_mul_of_nonneg_right hfirstRemainder (by linarith : 0 ≤ 1 + q)
    have hsecond := mul_le_mul_of_nonneg_right hsecondRemainder (by linarith : 0 ≤ 1 + q)
    have hfactorNonnegative : 0 ≤ lower * (1 + q) := mul_nonneg hlower.le (by linarith only [hq])
    have hfirstComparison := mul_le_mul_of_nonneg_left
      (profileMatrixAxial_le_viscous scale hscale first value covector viscosity hfirstNorm hviscosity)
      hfactorNonnegative
    have hsecondComparison := mul_le_mul_of_nonneg_left
      (profileMatrixAxial_le_viscous scale hscale second value' covector viscosity hsecondNorm hviscosity)
      hfactorNonnegative
    have hfirstViscous : c ≤ (lower * firstWeight) * (1 + q) := by
      nlinarith only [hfirstRadial, hfirstComparison]
    have hsecondViscous : c ≤ (lower * secondWeight) * (1 + q) := by
      nlinarith only [hsecondRadial, hsecondComparison]
    have hsumWeight := add_le_add (hfirstViscous.trans hfirst) (hsecondViscous.trans hsecond)
    have hqProduct : (1 + q) * q ≤ 2 * q ^ 2 := by nlinarith
    have hnonnegative : 0 ≤ AxialSchur.axialRemainder firstMatrix + AxialSchur.axialRemainder secondMatrix :=
      add_nonneg (AxialSchur.positive_matrix_factor firstMatrix hfirstModified).2.2.1.le
        (AxialSchur.positive_matrix_factor secondMatrix hsecondModified).2.2.1.le
    have hscaled := mul_le_mul_of_nonneg_right hsumWeight hqPositive.le
    have hscaledOther := mul_le_mul_of_nonneg_left hqProduct hnonnegative
    nlinarith only [hscaled, hscaledOther]
  have hradiusBound := mul_le_mul_of_nonneg_left hrdelta
    (show 0 ≤ 2 * factorConstant ^ 2 * coefficientBound ^ 2 * q by positivity)
  have hradialScaled := mul_le_mul_of_nonneg_left hradial hk.le
  have hsourceSimple : -4 * sourceBound * q ≤ sourceFirst - sourceSecond := by
    nlinarith only [hsourceLower, mul_nonneg hsourceBound (sub_nonneg.mpr hq)]
  have hstrict := mul_pos (sub_pos.mpr hdominance) hqPositive
  nlinarith only [hraw, hradiusBound, hradialScaled, hsourceSimple, hstrict]

end

end JSPPenrose.CoupledWarp
