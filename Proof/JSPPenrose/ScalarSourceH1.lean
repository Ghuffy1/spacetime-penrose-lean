module

public import JSPPenrose.ScalarClassicalH2
public import JSPPenrose.CoordinateRegularizedNormDerivative
public import Mathlib.Algebra.Order.Chebyshev

/-!
The first derivative of the density-weighted regularized scalar source is
controlled by the actual coordinate Hessian and gradient. Positive
regularization supplies genuine C1 regularity, and the constants are uniform
in the positive normalization scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem coordinate_gradient_contDiffAt_one {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) :
    ContDiffAt ℝ 1 (gradient function) point := by
  change ContDiffAt ℝ 1
    (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function other)) point
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    point (hfunction.fderiv_right (m := 1) (by norm_num))

theorem norm_vector_le_sum_abs_coordinates (vector : SpatialPoint) :
    ‖vector‖ ≤ ∑ index : SpatialIndex, |vector index| := by
  have hsum : vector = ∑ index : SpatialIndex, vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  calc
    ‖vector‖ = ‖∑ index : SpatialIndex, vector index • spatialDirection index‖ := congrArg norm hsum
    _ ≤ ∑ index : SpatialIndex, ‖vector index • spatialDirection index‖ := norm_sum_le _ _
    _ = ∑ index : SpatialIndex, |vector index| := by
      apply Finset.sum_congr rfl
      intro index _
      simp [norm_smul, spatialDirection, Real.norm_eq_abs]

theorem norm_operator_le_sum_abs_coordinates (operator : SpatialPoint →L[ℝ] SpatialPoint) :
    ‖operator‖ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      |operator (spatialDirection first) second| := by
  have hnonnegative : 0 ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      |operator (spatialDirection first) second| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply operator.opNorm_le_bound hnonnegative
  intro vector
  have hsum : vector = ∑ index : SpatialIndex, vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  have hcoordinate (index : SpatialIndex) : |vector index| ≤ ‖vector‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le vector index
  calc
    ‖operator vector‖ = ‖operator (∑ index : SpatialIndex, vector index • spatialDirection index)‖ :=
      congrArg (fun value => ‖operator value‖) hsum
    _ = ‖∑ index : SpatialIndex, vector index • operator (spatialDirection index)‖ := by
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ index : SpatialIndex, ‖vector index • operator (spatialDirection index)‖ := norm_sum_le _ _
    _ ≤ ∑ first : SpatialIndex, ‖vector‖ *
        (∑ second : SpatialIndex, |operator (spatialDirection first) second|) := by
      apply Finset.sum_le_sum
      intro index _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcoordinate index)
        (norm_vector_le_sum_abs_coordinates (operator (spatialDirection index)))
        (norm_nonneg _) (norm_nonneg _)
    _ = (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        |operator (spatialDirection first) second|) * ‖vector‖ := by
      rw [← Finset.mul_sum]
      ring

theorem gradient_derivative_coordinate {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) (first second : SpatialIndex) :
    fderiv ℝ (gradient function) point (spatialDirection first) second =
      partialD first (partialD second function) point := by
  have hgradient := (coordinate_gradient_contDiffAt_one hfunction).differentiableAt (by norm_num)
  have hprojected := (PiLp.proj 2 (fun _ : SpatialIndex => ℝ) second).hasFDerivAt.comp
    point hgradient.hasFDerivAt
  have hfunctionEq : (fun other => gradient function other second) = partialD second function := by
    funext other
    exact gradient_coordinate_apply function other second
  have hprojectedIdentity : fderiv ℝ (fun other => gradient function other second) point =
      (PiLp.proj 2 (fun _ : SpatialIndex => ℝ) second).comp (fderiv ℝ (gradient function) point) :=
    hprojected.fderiv
  have hderivative := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection first)) hprojectedIdentity
  rw [hfunctionEq] at hderivative
  exact hderivative.symm

theorem norm_gradient_derivative_sq_le_hessian_sum {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) :
    ‖fderiv ℝ (gradient function) point‖ ^ 2 ≤
      9 * ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (partialD first (partialD second function) point) ^ 2 := by
  have hbound := norm_operator_le_sum_abs_coordinates (fderiv ℝ (gradient function) point)
  simp_rw [gradient_derivative_coordinate hfunction] at hbound
  have hsquare := (sq_le_sq₀ (norm_nonneg (fderiv ℝ (gradient function) point)) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr hbound
  have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun pair : SpatialIndex × SpatialIndex =>
      |partialD pair.1 (partialD pair.2 function) point|)
  simp only [Fintype.card_prod, Fintype.card_fin, Finset.card_univ, Nat.cast_mul,
    Nat.cast_ofNat, sq_abs, Fintype.sum_prod_type] at hsum
  exact hsquare.trans (by simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using hsum)

namespace RegularizedNorm

def weightedCoordinateSource (coefficient : TensorField)
    (weight regularizer forcing function : SpatialPoint → ℝ) (scale : ℝ) (point : SpatialPoint) : ℝ :=
  weight point * metricValue (Elliptic.matrixCLM (coefficient point))
    (gradient function point) (scale * regularizer point) + scale * forcing point

theorem metricValue_le_sqrt_bound_mul_norm_add_abs
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint)
    (regularizer bound : ℝ) (hbound : 0 ≤ bound) (hcoefficient : ‖coefficient‖ ≤ bound)
    (hquadratic : 0 ≤ ⟪coefficient vector, vector⟫) :
    metricValue coefficient vector regularizer ≤ Real.sqrt bound * ‖vector‖ + |regularizer| := by
  have hquadraticBound : ⟪coefficient vector, vector⟫ ≤ bound * ‖vector‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc
      ‖coefficient vector‖ * ‖vector‖ ≤ bound * ‖vector‖ * ‖vector‖ :=
        mul_le_mul_of_nonneg_right ((coefficient.le_opNorm vector).trans
          (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg vector))) (norm_nonneg vector)
      _ = _ := by ring
  have hsquare : metricValue coefficient vector regularizer ^ 2 =
      ⟪coefficient vector, vector⟫ + regularizer ^ 2 :=
    Real.sq_sqrt (add_nonneg hquadratic (sq_nonneg _))
  change Real.sqrt (⟪coefficient vector, vector⟫ + regularizer ^ 2) ≤ _
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (abs_nonneg _))
  dsimp only [metricValue] at hsquare
  rw [hsquare]
  have hroot := Real.sq_sqrt hbound
  have habs := sq_abs regularizer
  nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg bound) (norm_nonneg vector))
    (abs_nonneg regularizer)]

theorem weightedCoordinateSource_contDiffAt_one
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hweight : ContDiffAt ℝ 1 weight point) (hregularizer : ContDiffAt ℝ 1 regularizer point)
    (hforcing : ContDiffAt ℝ 1 forcing point) (hfunction : ContDiffAt ℝ 2 function point)
    (hpositive : ∀ vector : SpatialPoint, 0 ≤
      ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (scale : ℝ) (hnonzero : scale * regularizer point ≠ 0) :
    ContDiffAt ℝ 1 (weightedCoordinateSource coefficient weight regularizer forcing function scale) point := by
  have hgradient := coordinate_gradient_contDiffAt_one hfunction
  have hoperator : ContDiffAt ℝ 1
      (fun other => matrixOperatorMap (coefficient other)) point :=
    matrixOperatorMap.contDiff.contDiffAt.comp point hcoefficient
  have hscaled : ContDiffAt ℝ 1 (fun other => scale * regularizer other) point :=
    contDiffAt_const.mul hregularizer
  have hsquare := ((hoperator.clm_apply hgradient).inner ℝ hgradient).add
    (hscaled.pow 2)
  have hnonzeroSquare :
      ⟪matrixOperatorMap (coefficient point) (gradient function point), gradient function point⟫ +
        (scale * regularizer point) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hpositive _) (sq_pos_of_ne_zero hnonzero)).ne'
  change ContDiffAt ℝ 1 (fun other => weight other * Real.sqrt
    (⟪matrixOperatorMap (coefficient other) (gradient function other), gradient function other⟫ +
      (scale * regularizer other) ^ 2) + scale * forcing other) point
  exact (hweight.mul (hsquare.sqrt hnonzeroSquare)).add (contDiffAt_const.mul hforcing)

theorem weightedCoordinateSource_derivative_bound
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hweight : ContDiffAt ℝ 1 weight point) (hregularizer : ContDiffAt ℝ 1 regularizer point)
    (hforcing : ContDiffAt ℝ 1 forcing point) (hfunction : ContDiffAt ℝ 2 function point)
    (ellipticity bound scale : ℝ) (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hscale : |scale| ≤ 1) (hnonzero : scale * regularizer point ≠ 0)
    (hcoercive : ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hcoefficientBound : ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hweightBound : |weight point| ≤ bound) (hweightDerivativeBound : ‖fderiv ℝ weight point‖ ≤ bound)
    (hregularizerBound : |regularizer point| ≤ bound)
    (hregularizerDerivativeBound : ‖fderiv ℝ regularizer point‖ ≤ bound)
    (hforcingDerivativeBound : ‖fderiv ℝ forcing point‖ ≤ bound) :
    ‖fderiv ℝ (weightedCoordinateSource coefficient weight regularizer forcing function scale) point‖ ≤
      (bound ^ 2 / Real.sqrt ellipticity) * ‖fderiv ℝ (gradient function) point‖ +
        (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
          bound * Real.sqrt bound) * ‖gradient function point‖ + (2 * bound ^ 2 + bound) := by
  have hcoefficientDifferentiable := hcoefficient.differentiableAt (by norm_num)
  have hweightDifferentiable := hweight.differentiableAt (by norm_num)
  have hregularizerDifferentiable := hregularizer.differentiableAt (by norm_num)
  have hforcingDifferentiable := hforcing.differentiableAt (by norm_num)
  have hgradientDifferentiable := (coordinate_gradient_contDiffAt_one hfunction).differentiableAt (by norm_num)
  let normValue := fun other => metricValue (Elliptic.matrixCLM (coefficient other))
    (gradient function other) (scale * regularizer other)
  obtain ⟨normDerivative, hnormDerivative, hnormBound⟩ :=
    hasFDerivAt_scaled_matrixValue_with_bound hcoefficientDifferentiable.hasFDerivAt
      ellipticity bound hellipticity hbound hcoercive hoperatorBound
      hgradientDifferentiable.hasFDerivAt hregularizerDifferentiable.hasFDerivAt scale (Or.inr hnonzero)
  change HasFDerivAt normValue normDerivative point at hnormDerivative
  have hnormNonnegative : 0 ≤ normValue point := Real.sqrt_nonneg _
  have hnormValueBound : normValue point ≤ Real.sqrt bound * ‖gradient function point‖ + bound := by
    refine (metricValue_le_sqrt_bound_mul_norm_add_abs _ _ _ _ hbound hoperatorBound
      ((mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive _))).trans ?_
    apply add_le_add le_rfl
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans
      (by simpa only [one_mul] using hregularizerBound)
  have hnormBound' : ‖normDerivative‖ ≤
      bound / Real.sqrt ellipticity * ‖fderiv ℝ (gradient function) point‖ +
        (‖matrixOperatorMap‖ * bound) / (2 * Real.sqrt ellipticity) * ‖gradient function point‖ + bound := by
    refine hnormBound.trans ?_
    apply add_le_add
    · apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoefficientBound (norm_nonneg matrixOperatorMap)) (by positivity))
        (norm_nonneg _)
    · exact (mul_le_mul hscale hregularizerDerivativeBound (norm_nonneg _) zero_le_one).trans_eq
        (one_mul bound)
  have hsourceDerivative := (hweightDifferentiable.hasFDerivAt.mul hnormDerivative).add
    (hforcingDifferentiable.hasFDerivAt.const_mul scale)
  have hsourceIdentity : fderiv ℝ
      (weightedCoordinateSource coefficient weight regularizer forcing function scale) point =
      weight point • normDerivative + normValue point • fderiv ℝ weight point +
        scale • fderiv ℝ forcing point := by
    have hfunctionEq : (weightedCoordinateSource coefficient weight regularizer forcing function scale) =
        (weight * normValue + fun other => scale * forcing other) := by
      funext other
      rfl
    rw [hfunctionEq]
    exact hsourceDerivative.fderiv
  rw [hsourceIdentity]
  calc
    _ ≤ ‖weight point • normDerivative‖ + ‖normValue point • fderiv ℝ weight point‖ +
        ‖scale • fderiv ℝ forcing point‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |weight point| * ‖normDerivative‖ + normValue point * ‖fderiv ℝ weight point‖ +
        |scale| * ‖fderiv ℝ forcing point‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnormNonnegative]
    _ ≤ bound * (bound / Real.sqrt ellipticity * ‖fderiv ℝ (gradient function) point‖ +
          (‖matrixOperatorMap‖ * bound) / (2 * Real.sqrt ellipticity) * ‖gradient function point‖ + bound) +
        (Real.sqrt bound * ‖gradient function point‖ + bound) * bound + bound := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul hweightBound hnormBound' (norm_nonneg _) hbound
        · exact mul_le_mul hnormValueBound hweightDerivativeBound (norm_nonneg _) (by positivity)
      · exact (mul_le_mul hscale hforcingDerivativeBound (norm_nonneg _) zero_le_one).trans_eq
          (one_mul bound)
    _ = _ := by ring

end RegularizedNorm

theorem derivative_square_le_of_hessian_gradient_growth
    (derivative hessian gradientSize hessianCoefficient gradientCoefficient constant : ℝ)
    (hhessian : 0 ≤ hessian) (hgradient : 0 ≤ gradientSize)
    (hhessianCoefficient : 0 ≤ hessianCoefficient) (hgradientCoefficient : 0 ≤ gradientCoefficient)
    (hconstant : 0 ≤ constant)
    (hbound : |derivative| ≤ hessianCoefficient * hessian + gradientCoefficient * gradientSize + constant) :
    derivative ^ 2 ≤ 4 * hessianCoefficient ^ 2 * hessian ^ 2 +
      4 * gradientCoefficient ^ 2 * gradientSize ^ 2 + 4 * constant ^ 2 := by
  have hnonnegative : 0 ≤ hessianCoefficient * hessian + gradientCoefficient * gradientSize + constant :=
    add_nonneg (add_nonneg (mul_nonneg hhessianCoefficient hhessian)
      (mul_nonneg hgradientCoefficient hgradient)) hconstant
  have hsquare := (sq_le_sq₀ (abs_nonneg derivative) hnonnegative).mpr hbound
  rw [sq_abs] at hsquare
  have hfirst : (hessianCoefficient * hessian + gradientCoefficient * gradientSize) ^ 2 ≤
      2 * ((hessianCoefficient * hessian) ^ 2 + (gradientCoefficient * gradientSize) ^ 2) := add_sq_le
  have hsecond : (hessianCoefficient * hessian + gradientCoefficient * gradientSize + constant) ^ 2 ≤
      2 * ((hessianCoefficient * hessian + gradientCoefficient * gradientSize) ^ 2 + constant ^ 2) := add_sq_le
  nlinarith [sq_nonneg constant]

namespace RegularizedNorm

theorem weightedCoordinateSource_partial_square_bound
    {coefficient : TensorField} {weight regularizer forcing function : SpatialPoint → ℝ}
    {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hweight : ContDiffAt ℝ 1 weight point) (hregularizer : ContDiffAt ℝ 1 regularizer point)
    (hforcing : ContDiffAt ℝ 1 forcing point) (hfunction : ContDiffAt ℝ 2 function point)
    (ellipticity bound scale : ℝ) (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hscale : |scale| ≤ 1) (hnonzero : scale * regularizer point ≠ 0)
    (hcoercive : ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hcoefficientBound : ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hweightBound : |weight point| ≤ bound) (hweightDerivativeBound : ‖fderiv ℝ weight point‖ ≤ bound)
    (hregularizerBound : |regularizer point| ≤ bound)
    (hregularizerDerivativeBound : ‖fderiv ℝ regularizer point‖ ≤ bound)
    (hforcingDerivativeBound : ‖fderiv ℝ forcing point‖ ≤ bound) (index : SpatialIndex) :
    (partialD index (weightedCoordinateSource coefficient weight regularizer forcing function scale) point) ^ 2 ≤
      36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 *
        (∑ first : SpatialIndex, ∑ second : SpatialIndex,
          (partialD first (partialD second function) point) ^ 2) +
      4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
        bound * Real.sqrt bound) ^ 2 * ‖gradient function point‖ ^ 2 +
      4 * (2 * bound ^ 2 + bound) ^ 2 := by
  have hderivative := weightedCoordinateSource_derivative_bound hcoefficient hweight hregularizer
    hforcing hfunction ellipticity bound scale hellipticity hbound hscale hnonzero hcoercive
    hoperatorBound hcoefficientBound hweightBound hweightDerivativeBound hregularizerBound
    hregularizerDerivativeBound hforcingDerivativeBound
  have hpartial : |partialD index
      (weightedCoordinateSource coefficient weight regularizer forcing function scale) point| ≤
      ‖fderiv ℝ (weightedCoordinateSource coefficient weight regularizer forcing function scale) point‖ := by
    simpa only [partialD, spatialDirection,
      PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using
      (fderiv ℝ (weightedCoordinateSource coefficient weight regularizer forcing function scale) point).le_opNorm
        (spatialDirection index)
  have hsquare := derivative_square_le_of_hessian_gradient_growth
    (partialD index (weightedCoordinateSource coefficient weight regularizer forcing function scale) point)
    ‖fderiv ℝ (gradient function) point‖ ‖gradient function point‖
    (bound ^ 2 / Real.sqrt ellipticity)
    (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) + bound * Real.sqrt bound)
    (2 * bound ^ 2 + bound) (norm_nonneg _) (norm_nonneg _) (by positivity) (by positivity) (by positivity)
    (hpartial.trans hderivative)
  refine hsquare.trans ?_
  have hessian := mul_le_mul_of_nonneg_left (norm_gradient_derivative_sq_le_hessian_sum hfunction)
    (by positivity : 0 ≤ 4 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2)
  nlinarith only [hessian]

theorem weightedCoordinateSource_partial_L2_bound
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (center : SpatialPoint) (radius ellipticity bound scale : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) (hscale : |scale| ≤ 1)
    (hcoefficient : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1 forcing point)
    (hfunction : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 2 function point)
    (hnonzero : ∀ point ∈ closedBall center radius, scale * regularizer point ≠ 0)
    (hcoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ∀ point ∈ closedBall center radius,
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hcoefficientBound : ∀ point ∈ closedBall center radius, ‖fderiv ℝ coefficient point‖ ≤ bound)
    (hweightBound : ∀ point ∈ closedBall center radius, |weight point| ≤ bound)
    (hweightDerivativeBound : ∀ point ∈ closedBall center radius, ‖fderiv ℝ weight point‖ ≤ bound)
    (hregularizerBound : ∀ point ∈ closedBall center radius, |regularizer point| ≤ bound)
    (hregularizerDerivativeBound : ∀ point ∈ closedBall center radius,
      ‖fderiv ℝ regularizer point‖ ≤ bound)
    (hforcingDerivativeBound : ∀ point ∈ closedBall center radius,
      ‖fderiv ℝ forcing point‖ ≤ bound)
    (hessianBound gradientBound : ℝ)
    (hhessianBound : (∫ point in closedBall center radius, ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second function) point) ^ 2) ≤ hessianBound)
    (hgradientBound : (∫ point in closedBall center radius, ‖gradient function point‖ ^ 2) ≤ gradientBound) :
    MemLp (weightedCoordinateSource coefficient weight regularizer forcing function scale)
      2 (volume.restrict (closedBall center radius)) ∧
    (HasWeakGradOn (ball center radius)
      (weightedCoordinateSource coefficient weight regularizer forcing function scale)
      (fun index => partialD index
        (weightedCoordinateSource coefficient weight regularizer forcing function scale))) ∧
      ∀ index : SpatialIndex,
        ∃ hpartial : MemLp
            (partialD index (weightedCoordinateSource coefficient weight regularizer forcing function scale))
            2 (volume.restrict (closedBall center radius)),
          ‖hpartial.toLp
              (partialD index (weightedCoordinateSource coefficient weight regularizer forcing function scale))‖ ^ 2 ≤
            36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 * hessianBound +
              4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
                bound * Real.sqrt bound) ^ 2 * gradientBound +
              4 * (2 * bound ^ 2 + bound) ^ 2 *
                (∫ _point in closedBall center radius, (1 : ℝ)) := by
  let source := weightedCoordinateSource coefficient weight regularizer forcing function scale
  let hessian := fun point => ∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (partialD first (partialD second function) point) ^ 2
  let hessianCoefficient := 36 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2
  let gradientCoefficient := 4 * (‖matrixOperatorMap‖ * bound ^ 2 / (2 * Real.sqrt ellipticity) +
    bound * Real.sqrt bound) ^ 2
  let constant := 4 * (2 * bound ^ 2 + bound) ^ 2
  have hsourceSmooth (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
      ContDiffAt ℝ 1 source point :=
    weightedCoordinateSource_contDiffAt_one (hcoefficient point hpoint) (hweight point hpoint)
      (hregularizer point hpoint) (hforcing point hpoint) (hfunction point hpoint)
      (fun vector => (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive point hpoint vector))
      scale (hnonzero point hpoint)
  have hsourceOn : ContDiffOn ℝ 1 source (ball center radius) := fun point hpoint =>
    (hsourceSmooth point (ball_subset_closedBall hpoint)).contDiffWithinAt
  have hsourceL2 : MemLp source 2 (volume.restrict (closedBall center radius)) :=
    memLp_two_of_continuousOn_compact isClosed_closedBall.measurableSet
      (isCompact_closedBall center radius) (Subset.rfl)
      (fun point hpoint => (hsourceSmooth point hpoint).continuousAt.continuousWithinAt)
  refine ⟨hsourceL2, hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hsourceOn, ?_⟩
  have hhessianContinuous : ContinuousOn hessian (closedBall center radius) := by
    intro point hpoint
    apply tendsto_finsetSum
    intro first _
    apply tendsto_finsetSum
    intro second _
    have hfirst : ContDiffAt ℝ 1 (partialD second function) point :=
      ((hfunction point hpoint).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hsecond : ContinuousAt (partialD first (partialD second function)) point :=
      (hfirst.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact hsecond.pow 2 |>.continuousWithinAt
  have hgradientContinuous : ContinuousOn (fun point => ‖gradient function point‖ ^ 2)
      (closedBall center radius) := fun point hpoint =>
    (coordinate_gradient_contDiffAt_one (hfunction point hpoint)).continuousAt.norm.pow 2 |>.continuousWithinAt
  have hhessianIntegrable : IntegrableOn hessian (closedBall center radius) volume :=
    hhessianContinuous.integrableOn_compact (isCompact_closedBall center radius)
  have hgradientIntegrable : IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (closedBall center radius) volume :=
    hgradientContinuous.integrableOn_compact (isCompact_closedBall center radius)
  let : IsFiniteMeasure (volume.restrict (closedBall center radius)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall center radius).measure_lt_top⟩
  intro index
  have hpartialContinuous : ContinuousOn (partialD index source) (closedBall center radius) := by
    intro point hpoint
    exact ((hsourceSmooth point hpoint).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const |>.continuousWithinAt
  have hpartial : MemLp (partialD index source) 2 (volume.restrict (closedBall center radius)) :=
    memLp_two_of_continuousOn_compact isClosed_closedBall.measurableSet
      (isCompact_closedBall center radius) (Subset.rfl) hpartialContinuous
  refine ⟨hpartial, ?_⟩
  rw [lp_norm_sq_eq_integral_sq hpartial]
  have hpointwise (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
      (partialD index source point) ^ 2 ≤ hessianCoefficient * hessian point +
        gradientCoefficient * ‖gradient function point‖ ^ 2 + constant :=
    weightedCoordinateSource_partial_square_bound (hcoefficient point hpoint) (hweight point hpoint)
      (hregularizer point hpoint) (hforcing point hpoint) (hfunction point hpoint)
      ellipticity bound scale hellipticity hbound hscale (hnonzero point hpoint)
      (hcoercive point hpoint) (hoperatorBound point hpoint) (hcoefficientBound point hpoint)
      (hweightBound point hpoint) (hweightDerivativeBound point hpoint) (hregularizerBound point hpoint)
      (hregularizerDerivativeBound point hpoint) (hforcingDerivativeBound point hpoint) index
  have hintegral := integral_mono_ae hpartial.integrable_sq
    (((hhessianIntegrable.const_mul hessianCoefficient).add
      (hgradientIntegrable.const_mul gradientCoefficient)).add (integrable_const constant))
    (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet hpointwise)
  rw [integral_add' ((hhessianIntegrable.const_mul hessianCoefficient).add
      (hgradientIntegrable.const_mul gradientCoefficient)) (integrable_const constant),
    integral_add' (hhessianIntegrable.const_mul hessianCoefficient)
      (hgradientIntegrable.const_mul gradientCoefficient)] at hintegral
  simp only [integral_const_mul] at hintegral
  calc
      _ ≤ hessianCoefficient * (∫ point in closedBall center radius, hessian point) +
          gradientCoefficient * (∫ point in closedBall center radius, ‖gradient function point‖ ^ 2) +
          ∫ _point in closedBall center radius, constant := hintegral
      _ ≤ hessianCoefficient * hessianBound + gradientCoefficient * gradientBound +
          constant * (∫ _point in closedBall center radius, (1 : ℝ)) := by
        have hconstantIntegral : (∫ _point in closedBall center radius, constant) =
            constant * (∫ _point in closedBall center radius, (1 : ℝ)) := by
          simpa only [mul_one] using
            (integral_const_mul (μ := volume.restrict (closedBall center radius))
              constant (fun _point : SpatialPoint => (1 : ℝ)))
        rw [hconstantIntegral]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hhessianBound (by positivity))
          (mul_le_mul_of_nonneg_left hgradientBound (by positivity))) le_rfl

end RegularizedNorm

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scaledCoordinateSource_eq_weightedCoordinateSource
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point)) :
    coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale point =
      RegularizedNorm.weightedCoordinateSource
        (fun other => (coordinateChart.metricInCoordinates data other)⁻¹)
        (fun other => Real.sqrt ((coordinateChart.metricInCoordinates data other).det) *
          drift (coordinateChart.chart.symm other))
        (regularizer ∘ coordinateChart.chart.symm)
        (fun other => Real.sqrt ((coordinateChart.metricInCoordinates data other).det) *
          forcing (coordinateChart.chart.symm other))
        (function ∘ coordinateChart.chart.symm) scale point := by
  unfold scaledCoordinateSource RegularizedNorm.weightedCoordinateSource
    SmoothInitialData.regularizedLaplacianSource SmoothInitialData.regularizedGradientNorm
    RegularizedNorm.metricValue
  rw [coordinateChart.gradientNorm_sq_eq_coordinate_inner_at data function hpoint hfunction]
  change Real.sqrt ((coordinateChart.metricInCoordinates data point).det) *
      (drift (coordinateChart.chart.symm point) *
          Real.sqrt (⟪Elliptic.matrixCLM ((coordinateChart.metricInCoordinates data point)⁻¹)
            (gradient (function ∘ coordinateChart.chart.symm) point),
            gradient (function ∘ coordinateChart.chart.symm) point⟫ +
            (scale * regularizer (coordinateChart.chart.symm point)) ^ 2) +
        scale * forcing (coordinateChart.chart.symm point)) = _
  simp only [Function.comp_apply]
  ring

/-- Actual scalar solutions have a source gradient in L2 with a uniform
bound. The fixed coefficient bounds precede the solution and normalization
scale, and the Hessian bound is obtained from the interior H2 estimate. -/
theorem exists_uniform_source_gradient_L2_on_closedBall
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ coordinateChart.chart.target)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hregionCutoff : ∀ point ∈ region, cutoff point = 1)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (hballRegion : closedBall center radius ⊆ region)
    (hcoefficient : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1
      (fun other => (coordinateChart.metricInCoordinates data other)⁻¹) point)
    (hweight : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1
      (fun other => Real.sqrt ((coordinateChart.metricInCoordinates data other).det) *
        drift (coordinateChart.chart.symm other)) point)
    (hregularizerSmooth : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1
      (regularizer ∘ coordinateChart.chart.symm) point)
    (hforcingSmooth : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 1
      (fun other => Real.sqrt ((coordinateChart.metricInCoordinates data other).det) *
        forcing (coordinateChart.chart.symm other)) point)
    (hregularizerNonzero : ∀ point ∈ closedBall center radius, regularizer (coordinateChart.chart.symm point) ≠ 0)
    (ellipticity coefficientBound : ℝ) (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ point ∈ closedBall center radius, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤
        ⟪coordinatePrincipal (coordinateChart.metricInCoordinates data) point vector, vector⟫)
    (hoperatorBound : ∀ point ∈ closedBall center radius,
      ‖coordinatePrincipal (coordinateChart.metricInCoordinates data) point‖ ≤ coefficientBound)
    (hinverseDerivativeBound : ∀ point ∈ closedBall center radius,
      ‖fderiv ℝ (fun other => (coordinateChart.metricInCoordinates data other)⁻¹) point‖ ≤ coefficientBound)
    (hweightBound : ∀ point ∈ closedBall center radius,
      |Real.sqrt ((coordinateChart.metricInCoordinates data point).det) * drift (coordinateChart.chart.symm point)| ≤
        coefficientBound)
    (hweightDerivativeBound : ∀ point ∈ closedBall center radius,
      ‖fderiv ℝ (fun other => Real.sqrt ((coordinateChart.metricInCoordinates data other).det) *
        drift (coordinateChart.chart.symm other)) point‖ ≤ coefficientBound)
    (hregularizerBound : ∀ point ∈ closedBall center radius,
      |regularizer (coordinateChart.chart.symm point)| ≤ coefficientBound)
    (hregularizerDerivativeBound : ∀ point ∈ closedBall center radius,
      ‖fderiv ℝ (regularizer ∘ coordinateChart.chart.symm) point‖ ≤ coefficientBound)
    (hforcingDerivativeBound : ∀ point ∈ closedBall center radius,
      ‖fderiv ℝ (fun other => Real.sqrt ((coordinateChart.metricInCoordinates data other).det) *
        forcing (coordinateChart.chart.symm other)) point‖ ≤ coefficientBound) :
    ∃ constant ≥ (0 : ℝ), ∀ function : M → ℝ, ∀ scale bound : ℝ,
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (coordinateChart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (coordinateChart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (coordinateChart.chart.symm point)| ≤ bound) →
      MemLp (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
        2 (volume.restrict (closedBall center radius)) ∧
      HasWeakGradOn (ball center radius)
        (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)
        (fun index => partialD index
          (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale)) ∧
      ∀ index : SpatialIndex,
        ∃ hpartial : MemLp
            (partialD index (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale))
            2 (volume.restrict (closedBall center radius)),
          ‖hpartial.toLp
              (partialD index (coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale))‖ ^ 2 ≤
            constant * (1 + bound) ^ 2 := by
  let inverse := fun point => (coordinateChart.metricInCoordinates data point)⁻¹
  let weight := fun point => Real.sqrt ((coordinateChart.metricInCoordinates data point).det) *
    drift (coordinateChart.chart.symm point)
  let reg := regularizer ∘ coordinateChart.chart.symm
  let force := fun point => Real.sqrt ((coordinateChart.metricInCoordinates data point).det) *
    forcing (coordinateChart.chart.symm point)
  obtain ⟨hessianConstant, hhessianConstant, hessianEstimate⟩ :=
    coordinateChart.exists_uniform_classical_secondPartials_L2_on_closedBall data drift regularizer forcing
      hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget region hregion hregionCutoff
      center radius hradius hballRegion
  obtain ⟨gradientConstant, hgradientConstant, gradientEstimate⟩ :=
    coordinateChart.exists_uniform_cutoff_gradient_L2_bound data drift regularizer forcing
      hdrift hregularizer hforcing cutoff hcutoff hsupport hnonempty htarget
  let hessianWeight := 36 * (coefficientBound ^ 2 / Real.sqrt ellipticity) ^ 2
  let gradientWeight := 4 * (‖RegularizedNorm.matrixOperatorMap‖ * coefficientBound ^ 2 /
    (2 * Real.sqrt ellipticity) + coefficientBound * Real.sqrt coefficientBound) ^ 2
  let forcingWeight := 4 * (2 * coefficientBound ^ 2 + coefficientBound) ^ 2
  let volumeMass := ∫ _point in closedBall center radius, (1 : ℝ)
  let constant := hessianWeight * (9 * hessianConstant ^ 2) +
    gradientWeight * gradientConstant + forcingWeight * volumeMass
  have hvolumeMass : 0 ≤ volumeMass := integral_nonneg fun _ => zero_le_one
  have hconstant : 0 ≤ constant := by dsimp only [constant, hessianWeight, gradientWeight, forcingWeight]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hscaleNonzero hfunction hequation hvalue
  let coordinate := function ∘ coordinateChart.chart.symm
  let actualSource := coordinateChart.scaledCoordinateSource data function drift regularizer forcing scale
  let writtenSource := RegularizedNorm.weightedCoordinateSource inverse weight reg force coordinate scale
  have hregionSupport : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hregionCutoff point hpoint]
    exact one_ne_zero
  have hcoordinate (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
      ContDiffAt ℝ 2 coordinate point :=
    coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function
      (htarget (hregionSupport (hballRegion hpoint))) (hfunction point (hregionSupport (hballRegion hpoint)))
  have hsourceEq : EqOn actualSource writtenSource region := by
    intro point hpoint
    exact coordinateChart.scaledCoordinateSource_eq_weightedCoordinateSource data function drift regularizer forcing
      scale (htarget (hregionSupport hpoint)) ((hfunction point (hregionSupport hpoint)).mdifferentiableAt (by norm_num))
  have hsourceEventually (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
      actualSource =ᶠ[𝓝 point] writtenSource := by
    filter_upwards [hregion.mem_nhds (hballRegion hpoint)] with other hother
    exact hsourceEq hother
  have hsourcePartialEq (index : SpatialIndex) : EqOn (partialD index actualSource)
      (partialD index writtenSource) (closedBall center radius) := by
    intro point hpoint
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
      ((hsourceEventually point hpoint).fderiv_eq (𝕜 := ℝ))
  obtain ⟨_, _, hhessianIntegral⟩ := hessianEstimate function scale bound hbound hscale hfunction hequation hvalue
  obtain ⟨hgradientIntegrable, hgradientIntegral⟩ :=
    gradientEstimate function scale bound hbound hscale hfunction hequation hvalue
  have hgradientOnBall : (∫ point in closedBall center radius, ‖gradient coordinate point‖ ^ 2) ≤
      gradientConstant * (1 + bound) ^ 2 := by
    have hcutoffOne : ∀ point ∈ closedBall center radius, cutoff point = 1 :=
      fun point hpoint => hregionCutoff point (hballRegion hpoint)
    calc
      _ = ∫ point in closedBall center radius, cutoff point ^ 2 * ‖gradient coordinate point‖ ^ 2 := by
        apply setIntegral_congr_fun isClosed_closedBall.measurableSet
        intro point hpoint
        dsimp only
        rw [hcutoffOne point hpoint, one_pow, one_mul]
      _ ≤ ∫ point, cutoff point ^ 2 * ‖gradient coordinate point‖ ^ 2 :=
        setIntegral_le_integral hgradientIntegrable (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ gradientConstant * (1 + bound ^ 2) := hgradientIntegral
      _ ≤ gradientConstant * (1 + bound) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hgradientConstant
  obtain ⟨hwrittenSource, _, hwrittenPartials⟩ := RegularizedNorm.weightedCoordinateSource_partial_L2_bound
    inverse weight reg force coordinate center radius ellipticity coefficientBound scale
    hellipticity hcoefficientBound hscale hcoefficient hweight hregularizerSmooth hforcingSmooth hcoordinate
    (fun point hpoint => mul_ne_zero hscaleNonzero (hregularizerNonzero point hpoint)) hcoercive
    hoperatorBound hinverseDerivativeBound hweightBound hweightDerivativeBound hregularizerBound
    hregularizerDerivativeBound hforcingDerivativeBound
    (9 * hessianConstant ^ 2 * (1 + bound) ^ 2) (gradientConstant * (1 + bound) ^ 2)
    hhessianIntegral hgradientOnBall
  have hactualSourceL2 : MemLp actualSource 2 (volume.restrict (closedBall center radius)) :=
    hwrittenSource.ae_eq
      ((hsourceEq.mono hballRegion).aeEq_restrict isClosed_closedBall.measurableSet).symm
  have hactualOn : ContDiffOn ℝ 1 actualSource (ball center radius) := by
    intro point hpoint
    have hwritten := RegularizedNorm.weightedCoordinateSource_contDiffAt_one
      (hcoefficient point (ball_subset_closedBall hpoint)) (hweight point (ball_subset_closedBall hpoint))
      (hregularizerSmooth point (ball_subset_closedBall hpoint)) (hforcingSmooth point (ball_subset_closedBall hpoint))
      (hcoordinate point (ball_subset_closedBall hpoint))
      (fun vector => (mul_nonneg hellipticity.le (sq_nonneg _)).trans
        (hcoercive point (ball_subset_closedBall hpoint) vector)) scale
      (mul_ne_zero hscaleNonzero (hregularizerNonzero point (ball_subset_closedBall hpoint)))
    exact (hwritten.congr_of_eventuallyEq (hsourceEventually point (ball_subset_closedBall hpoint))).contDiffWithinAt
  refine ⟨hactualSourceL2, hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hactualOn, ?_⟩
  intro index
  obtain ⟨hwritten, hwrittenBound⟩ := hwrittenPartials index
  have hpartial : MemLp (partialD index actualSource) 2 (volume.restrict (closedBall center radius)) :=
    hwritten.ae_eq ((hsourcePartialEq index).aeEq_restrict isClosed_closedBall.measurableSet).symm
  refine ⟨hpartial, ?_⟩
  have hclasses : hpartial.toLp (partialD index actualSource) = hwritten.toLp (partialD index writtenSource) :=
    MemLp.toLp_congr hpartial hwritten ((hsourcePartialEq index).aeEq_restrict isClosed_closedBall.measurableSet)
  rw [hclasses]
  refine hwrittenBound.trans ?_
  change hessianWeight * (9 * hessianConstant ^ 2 * (1 + bound) ^ 2) +
      gradientWeight * (gradientConstant * (1 + bound) ^ 2) + forcingWeight * volumeMass ≤
    constant * (1 + bound) ^ 2
  have hforcingWeight : 0 ≤ forcingWeight := by
    change 0 ≤ 4 * (2 * coefficientBound ^ 2 + coefficientBound) ^ 2
    positivity
  have hmass : forcingWeight * volumeMass ≤ forcingWeight * volumeMass * (1 + bound) ^ 2 := by
    have hlarge : 1 ≤ (1 + bound) ^ 2 := by nlinarith
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlarge (mul_nonneg hforcingWeight hvolumeMass)
  calc
    _ ≤ hessianWeight * (9 * hessianConstant ^ 2 * (1 + bound) ^ 2) +
        gradientWeight * (gradientConstant * (1 + bound) ^ 2) +
          forcingWeight * volumeMass * (1 + bound) ^ 2 := add_le_add le_rfl hmass
    _ = constant * (1 + bound) ^ 2 := by
      dsimp only [constant]
      ring

end SmoothCoordinateChart

end

end JSPPenrose
