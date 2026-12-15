module

public import JSPPenrose.RegularizedNormDerivative
public import JSPPenrose.ScalarEnergyEstimate

/-!
First derivatives of a regularized norm for a varying positive quadratic
form. The estimates use the coefficient itself and its first derivative.
They hold uniformly as the scalar regularizer tends to zero at every point
where the vector-regularizer pair is nonzero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.RegularizedNorm

noncomputable section

open Filter
open scoped Topology RealInnerProductSpace Matrix.Norms.Elementwise

def metricValue (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer : ℝ) : ℝ :=
  Real.sqrt (⟪coefficient vector, vector⟫ + regularizer ^ 2)

def metricSquareDerivative (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer : ℝ)
    (coefficientDerivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint)
    (vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint)
    (regularizerDerivative : SpatialPoint →L[ℝ] ℝ) : SpatialPoint →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (coefficient vector, vector)).comp
    ((coefficient.comp vectorDerivative + coefficientDerivative.flip vector).prod vectorDerivative) +
      (2 * regularizer) • regularizerDerivative

theorem metricSquareDerivative_apply
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer : ℝ)
    (coefficientDerivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint)
    (vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint)
    (regularizerDerivative : SpatialPoint →L[ℝ] ℝ) (direction : SpatialPoint) :
    metricSquareDerivative coefficient vector regularizer coefficientDerivative
        vectorDerivative regularizerDerivative direction =
      ⟪coefficient vector, vectorDerivative direction⟫ +
        ⟪coefficient (vectorDerivative direction), vector⟫ +
        ⟪coefficientDerivative direction vector, vector⟫ +
        2 * regularizer * regularizerDerivative direction := by
  simp only [metricSquareDerivative, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply, _root_.smul_apply,
    fderivInnerCLM_apply, inner_add_left, smul_eq_mul]
  ring

theorem metricValue_lower_bounds
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer ellipticity : ℝ)
    (hellipticity : 0 < ellipticity)
    (hcoercive : ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫) :
    Real.sqrt ellipticity * ‖vector‖ ≤ metricValue coefficient vector regularizer ∧
      |regularizer| ≤ metricValue coefficient vector regularizer := by
  have hquadratic : 0 ≤ ⟪coefficient vector, vector⟫ :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans hcoercive
  have hsquare : metricValue coefficient vector regularizer ^ 2 =
      ⟪coefficient vector, vector⟫ + regularizer ^ 2 :=
    Real.sq_sqrt (add_nonneg hquadratic (sq_nonneg _))
  dsimp only [metricValue] at hsquare
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt hellipticity.le, hsquare]
    exact hcoercive.trans (le_add_of_nonneg_right (sq_nonneg _))
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, hsquare]
    exact le_add_of_nonneg_left hquadratic

theorem metricValue_pos_of_nonzero
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer ellipticity : ℝ)
    (hellipticity : 0 < ellipticity)
    (hcoercive : ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫)
    (hnonzero : vector ≠ 0 ∨ regularizer ≠ 0) :
    0 < metricValue coefficient vector regularizer := by
  obtain ⟨hvector, hregularizer⟩ :=
    metricValue_lower_bounds coefficient vector regularizer ellipticity hellipticity hcoercive
  rcases hnonzero with hv | he
  · exact (mul_pos (Real.sqrt_pos.mpr hellipticity) (norm_pos_iff.mpr hv)).trans_le hvector
  · exact (abs_pos.mpr he).trans_le hregularizer

theorem hasFDerivAt_metricValue
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {vector : SpatialPoint → SpatialPoint} {regularizer : SpatialPoint → ℝ}
    {point : SpatialPoint}
    {coefficientDerivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint}
    {vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint}
    {regularizerDerivative : SpatialPoint →L[ℝ] ℝ}
    (hcoefficient : HasFDerivAt coefficient coefficientDerivative point)
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ellipticity * ‖vector point‖ ^ 2 ≤
      ⟪coefficient point (vector point), vector point⟫)
    (hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0) :
    HasFDerivAt
      (fun other => metricValue (coefficient other) (vector other) (regularizer other))
      ((1 / (2 * metricValue (coefficient point) (vector point) (regularizer point))) •
        metricSquareDerivative (coefficient point) (vector point) (regularizer point)
          coefficientDerivative vectorDerivative regularizerDerivative) point := by
  have hsquare : HasFDerivAt
      (fun other => ⟪coefficient other (vector other), vector other⟫ + regularizer other ^ 2)
      (metricSquareDerivative (coefficient point) (vector point) (regularizer point)
        coefficientDerivative vectorDerivative regularizerDerivative) point := by
    have hcalc := ((hcoefficient.clm_apply hvector).inner ℝ hvector).add (hregularizer.pow 2)
    convert hcalc using 1
    ext direction
    simp only [metricSquareDerivative, _root_.add_apply, _root_.smul_apply,
      Nat.cast_ofNat, Nat.reduceSub, nsmul_eq_mul, pow_one]
  have hpositive := metricValue_pos_of_nonzero (coefficient point) (vector point)
    (regularizer point) ellipticity hellipticity hcoercive hnonzero
  have hnonzeroSquare : ⟪coefficient point (vector point), vector point⟫ +
      regularizer point ^ 2 ≠ 0 := by
    exact (Real.sqrt_pos.mp hpositive).ne'
  exact hsquare.sqrt hnonzeroSquare

private theorem abs_inner_operator_le
    (operator : SpatialPoint →L[ℝ] SpatialPoint) (first second : SpatialPoint) :
    |⟪operator first, second⟫| ≤ ‖operator‖ * ‖first‖ * ‖second‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (operator.le_opNorm first) (norm_nonneg second))

theorem norm_metricSquareDerivative_le
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer : ℝ)
    (coefficientDerivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint)
    (vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint)
    (regularizerDerivative : SpatialPoint →L[ℝ] ℝ)
    (coefficientBound derivativeBound : ℝ)
    (hcoefficientBound : 0 ≤ coefficientBound) (hderivativeBound : 0 ≤ derivativeBound)
    (hcoefficient : ‖coefficient‖ ≤ coefficientBound)
    (hderivative : ‖coefficientDerivative‖ ≤ derivativeBound) :
    ‖metricSquareDerivative coefficient vector regularizer coefficientDerivative
        vectorDerivative regularizerDerivative‖ ≤
      2 * coefficientBound * ‖vector‖ * ‖vectorDerivative‖ +
        derivativeBound * ‖vector‖ ^ 2 + 2 * |regularizer| * ‖regularizerDerivative‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro direction
  have hvector := vectorDerivative.le_opNorm direction
  have hregularizer := regularizerDerivative.le_opNorm direction
  have hcoefficientDerivative := coefficientDerivative.le_opNorm direction
  have hfirst : |⟪coefficient vector, vectorDerivative direction⟫| ≤
      coefficientBound * ‖vector‖ * ‖vectorDerivative‖ * ‖direction‖ := by
    refine (abs_inner_operator_le coefficient vector (vectorDerivative direction)).trans ?_
    calc
      ‖coefficient‖ * ‖vector‖ * ‖vectorDerivative direction‖ ≤
          coefficientBound * ‖vector‖ * (‖vectorDerivative‖ * ‖direction‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _)) hvector
          (norm_nonneg _) (mul_nonneg hcoefficientBound (norm_nonneg _))
      _ = _ := by ring
  have hsecond : |⟪coefficient (vectorDerivative direction), vector⟫| ≤
      coefficientBound * ‖vector‖ * ‖vectorDerivative‖ * ‖direction‖ := by
    refine (abs_inner_operator_le coefficient (vectorDerivative direction) vector).trans ?_
    calc
      ‖coefficient‖ * ‖vectorDerivative direction‖ * ‖vector‖ ≤
          coefficientBound * (‖vectorDerivative‖ * ‖direction‖) * ‖vector‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcoefficient hvector (norm_nonneg _) hcoefficientBound) (norm_nonneg _)
      _ = _ := by ring
  have hthird : |⟪coefficientDerivative direction vector, vector⟫| ≤
      derivativeBound * ‖vector‖ ^ 2 * ‖direction‖ := by
    refine (abs_inner_operator_le (coefficientDerivative direction) vector vector).trans ?_
    calc
      ‖coefficientDerivative direction‖ * ‖vector‖ * ‖vector‖ ≤
          (derivativeBound * ‖direction‖) * ‖vector‖ * ‖vector‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (hcoefficientDerivative.trans
              (mul_le_mul_of_nonneg_right hderivative (norm_nonneg _))) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have hfourth : |2 * regularizer * regularizerDerivative direction| ≤
      2 * |regularizer| * ‖regularizerDerivative‖ * ‖direction‖ := by
    have hregularizerAbs : |regularizerDerivative direction| ≤
        ‖regularizerDerivative‖ * ‖direction‖ := by
      simpa only [Real.norm_eq_abs] using hregularizer
    calc
      _ = 2 * |regularizer| * |regularizerDerivative direction| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤
          2 * |regularizer| * (‖regularizerDerivative‖ * ‖direction‖) :=
        mul_le_mul_of_nonneg_left hregularizerAbs (by positivity)
      _ = _ := by ring
  rw [Real.norm_eq_abs, metricSquareDerivative_apply]
  calc
    _ ≤ |⟪coefficient vector, vectorDerivative direction⟫| +
        |⟪coefficient (vectorDerivative direction), vector⟫| +
        |⟪coefficientDerivative direction vector, vector⟫| +
        |2 * regularizer * regularizerDerivative direction| := by
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ coefficientBound * ‖vector‖ * ‖vectorDerivative‖ * ‖direction‖ +
        coefficientBound * ‖vector‖ * ‖vectorDerivative‖ * ‖direction‖ +
        derivativeBound * ‖vector‖ ^ 2 * ‖direction‖ +
        2 * |regularizer| * ‖regularizerDerivative‖ * ‖direction‖ :=
      add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth
    _ = _ := by ring

theorem norm_derivative_metricValue_le_of_nonzero
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {vector : SpatialPoint → SpatialPoint} {regularizer : SpatialPoint → ℝ}
    {point : SpatialPoint}
    {coefficientDerivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint}
    {vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint}
    {regularizerDerivative valueDerivative : SpatialPoint →L[ℝ] ℝ}
    (hcoefficient : HasFDerivAt coefficient coefficientDerivative point)
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (hvalue : HasFDerivAt
      (fun other => metricValue (coefficient other) (vector other) (regularizer other))
      valueDerivative point)
    (ellipticity coefficientBound derivativeBound : ℝ)
    (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hderivativeBound : 0 ≤ derivativeBound)
    (hcoercive : ellipticity * ‖vector point‖ ^ 2 ≤
      ⟪coefficient point (vector point), vector point⟫)
    (hcoefficientNorm : ‖coefficient point‖ ≤ coefficientBound)
    (hderivativeNorm : ‖coefficientDerivative‖ ≤ derivativeBound)
    (hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0) :
    ‖valueDerivative‖ ≤
      coefficientBound / Real.sqrt ellipticity * ‖vectorDerivative‖ +
        derivativeBound / (2 * Real.sqrt ellipticity) * ‖vector point‖ +
        ‖regularizerDerivative‖ := by
  let value := metricValue (coefficient point) (vector point) (regularizer point)
  have hvaluePositive : 0 < value := metricValue_pos_of_nonzero (coefficient point)
    (vector point) (regularizer point) ellipticity hellipticity hcoercive hnonzero
  have hrootPositive : 0 < Real.sqrt ellipticity := Real.sqrt_pos.mpr hellipticity
  have hcalculus := hasFDerivAt_metricValue hcoefficient hvector hregularizer
    ellipticity hellipticity hcoercive hnonzero
  have hderivative : valueDerivative = (1 / (2 * value)) •
      metricSquareDerivative (coefficient point) (vector point) (regularizer point)
        coefficientDerivative vectorDerivative regularizerDerivative :=
    hvalue.unique hcalculus
  obtain ⟨hvectorLower, hregularizerLower⟩ := metricValue_lower_bounds (coefficient point)
    (vector point) (regularizer point) ellipticity hellipticity hcoercive
  have hvectorRatio : ‖vector point‖ / value ≤ 1 / Real.sqrt ellipticity := by
    apply (div_le_div_iff₀ hvaluePositive hrootPositive).mpr
    simpa only [one_mul, mul_comm] using hvectorLower
  have hregularizerRatio : |regularizer point| / value ≤ 1 :=
    (div_le_one hvaluePositive).mpr hregularizerLower
  have hbound := norm_metricSquareDerivative_le (coefficient point) (vector point)
    (regularizer point) coefficientDerivative vectorDerivative regularizerDerivative
    coefficientBound derivativeBound hcoefficientBound hderivativeBound
    hcoefficientNorm hderivativeNorm
  rw [hderivative, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (mul_pos (by norm_num) hvaluePositive))]
  calc
    _ ≤ (1 / (2 * value)) *
        (2 * coefficientBound * ‖vector point‖ * ‖vectorDerivative‖ +
          derivativeBound * ‖vector point‖ ^ 2 +
          2 * |regularizer point| * ‖regularizerDerivative‖) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = coefficientBound * (‖vector point‖ / value) * ‖vectorDerivative‖ +
        (derivativeBound / 2 * ‖vector point‖) * (‖vector point‖ / value) +
        (|regularizer point| / value) * ‖regularizerDerivative‖ := by ring
    _ ≤ coefficientBound * (1 / Real.sqrt ellipticity) * ‖vectorDerivative‖ +
        (derivativeBound / 2 * ‖vector point‖) * (1 / Real.sqrt ellipticity) +
        1 * ‖regularizerDerivative‖ := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvectorRatio hcoefficientBound) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left hvectorRatio (by positivity)
      · exact mul_le_mul_of_nonneg_right hregularizerRatio (norm_nonneg _)
    _ = _ := by ring

/-- Any existing derivative obeys the bound at a zero pair as well. At that
pair the nonnegative square root has a local minimum, so its derivative is zero. -/
theorem norm_derivative_metricValue_le
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {vector : SpatialPoint → SpatialPoint} {regularizer : SpatialPoint → ℝ}
    {point : SpatialPoint}
    {coefficientDerivative : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint}
    {vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint}
    {regularizerDerivative valueDerivative : SpatialPoint →L[ℝ] ℝ}
    (hcoefficient : HasFDerivAt coefficient coefficientDerivative point)
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (hvalue : HasFDerivAt
      (fun other => metricValue (coefficient other) (vector other) (regularizer other))
      valueDerivative point)
    (ellipticity coefficientBound derivativeBound : ℝ)
    (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound) (hderivativeBound : 0 ≤ derivativeBound)
    (hcoercive : ellipticity * ‖vector point‖ ^ 2 ≤
      ⟪coefficient point (vector point), vector point⟫)
    (hcoefficientNorm : ‖coefficient point‖ ≤ coefficientBound)
    (hderivativeNorm : ‖coefficientDerivative‖ ≤ derivativeBound) :
    ‖valueDerivative‖ ≤
      coefficientBound / Real.sqrt ellipticity * ‖vectorDerivative‖ +
        derivativeBound / (2 * Real.sqrt ellipticity) * ‖vector point‖ +
        ‖regularizerDerivative‖ := by
  by_cases hnonzero : vector point ≠ 0 ∨ regularizer point ≠ 0
  · exact norm_derivative_metricValue_le_of_nonzero hcoefficient hvector hregularizer hvalue
      ellipticity coefficientBound derivativeBound hellipticity hcoefficientBound hderivativeBound
      hcoercive hcoefficientNorm hderivativeNorm hnonzero
  · push Not at hnonzero
    have hminimum : IsLocalMin
        (fun other => metricValue (coefficient other) (vector other) (regularizer other)) point := by
      apply Filter.Eventually.of_forall
      intro other
      simp only [metricValue, hnonzero.1, hnonzero.2, map_zero, inner_zero_left,
        zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
      exact Real.sqrt_nonneg _
    rw [hminimum.hasFDerivAt_eq_zero hvalue, norm_zero]
    positivity

/-- The matrix-to-operator map is a fixed continuous linear map, so its norm
introduces only a dimension-dependent constant in the coefficient derivative. -/
def matrixOperatorMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap

theorem hasFDerivAt_scaled_matrixValue_with_bound
    {coefficient : TensorField} {point : SpatialPoint}
    {coefficientDerivative : SpatialPoint →L[ℝ] CovariantTensor}
    (hcoefficient : HasFDerivAt coefficient coefficientDerivative point)
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ value : SpatialPoint, ellipticity * ‖value‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hcoefficientNorm : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ coefficientBound)
    {vector : SpatialPoint → SpatialPoint} {regularizer : SpatialPoint → ℝ}
    {vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint}
    {regularizerDerivative : SpatialPoint →L[ℝ] ℝ}
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (scale : ℝ) (hnonzero : vector point ≠ 0 ∨ scale * regularizer point ≠ 0) :
    ∃ valueDerivative : SpatialPoint →L[ℝ] ℝ,
      HasFDerivAt (fun other => Real.sqrt
        (⟪Elliptic.matrixCLM (coefficient other) (vector other), vector other⟫ +
          (scale * regularizer other) ^ 2)) valueDerivative point ∧
        ‖valueDerivative‖ ≤
          coefficientBound / Real.sqrt ellipticity * ‖vectorDerivative‖ +
            (‖matrixOperatorMap‖ * ‖coefficientDerivative‖) /
              (2 * Real.sqrt ellipticity) * ‖vector point‖ +
            |scale| * ‖regularizerDerivative‖ := by
  let operator := fun other => matrixOperatorMap (coefficient other)
  let operatorDerivative := matrixOperatorMap.comp coefficientDerivative
  have hoperator : HasFDerivAt operator operatorDerivative point :=
    matrixOperatorMap.hasFDerivAt.comp point hcoefficient
  have hoperatorCoercive : ellipticity * ‖vector point‖ ^ 2 ≤
      ⟪operator point (vector point), vector point⟫ := hcoercive (vector point)
  have hoperatorNorm : ‖operator point‖ ≤ coefficientBound := hcoefficientNorm
  have hscaled : HasFDerivAt (fun other => scale * regularizer other)
      (scale • regularizerDerivative) point :=
    hregularizer.const_mul scale
  have hvalue := hasFDerivAt_metricValue hoperator hvector hscaled ellipticity
    hellipticity hoperatorCoercive hnonzero
  refine ⟨(1 / (2 * metricValue (operator point) (vector point) (scale * regularizer point))) •
    metricSquareDerivative (operator point) (vector point) (scale * regularizer point)
      operatorDerivative vectorDerivative (scale • regularizerDerivative), ?_, ?_⟩
  · have hfunction :
        (fun other => Real.sqrt
          (⟪Elliptic.matrixCLM (coefficient other) (vector other), vector other⟫ +
            (scale * regularizer other) ^ 2)) =
        (fun other => metricValue (operator other) (vector other) (scale * regularizer other)) := by
      funext other
      rfl
    rw [hfunction]
    exact hvalue
  · have hbound := norm_derivative_metricValue_le_of_nonzero hoperator hvector hscaled hvalue
      ellipticity coefficientBound (‖matrixOperatorMap‖ * ‖coefficientDerivative‖)
      hellipticity hcoefficientBound
      (mul_nonneg (norm_nonneg matrixOperatorMap) (norm_nonneg coefficientDerivative))
      hoperatorCoercive hoperatorNorm
      (ContinuousLinearMap.opNorm_comp_le _ _) hnonzero
    simpa only [norm_smul, Real.norm_eq_abs] using hbound

/-- Matrix coefficients and an actual normalization scale give a bound for
the total Fréchet derivative, including the zero-pair convention. -/
theorem norm_fderiv_scaled_matrixValue_le
    {coefficient : TensorField} {point : SpatialPoint}
    {coefficientDerivative : SpatialPoint →L[ℝ] CovariantTensor}
    (hcoefficient : HasFDerivAt coefficient coefficientDerivative point)
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ value : SpatialPoint, ellipticity * ‖value‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hcoefficientNorm : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ coefficientBound)
    {vector : SpatialPoint → SpatialPoint} {regularizer : SpatialPoint → ℝ}
    {vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint}
    {regularizerDerivative : SpatialPoint →L[ℝ] ℝ}
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point) (scale : ℝ) :
    ‖fderiv ℝ (fun other => Real.sqrt
        (⟪Elliptic.matrixCLM (coefficient other) (vector other), vector other⟫ +
          (scale * regularizer other) ^ 2)) point‖ ≤
      coefficientBound / Real.sqrt ellipticity * ‖vectorDerivative‖ +
        (‖matrixOperatorMap‖ * ‖coefficientDerivative‖) /
          (2 * Real.sqrt ellipticity) * ‖vector point‖ +
        |scale| * ‖regularizerDerivative‖ := by
  let scalar := fun other => Real.sqrt
    (⟪Elliptic.matrixCLM (coefficient other) (vector other), vector other⟫ +
      (scale * regularizer other) ^ 2)
  by_cases hscalar : DifferentiableAt ℝ scalar point
  · have hoperator : HasFDerivAt
        (fun other => matrixOperatorMap (coefficient other))
        (matrixOperatorMap.comp coefficientDerivative) point :=
      matrixOperatorMap.hasFDerivAt.comp point hcoefficient
    have hscaled : HasFDerivAt (fun other => scale * regularizer other)
        (scale • regularizerDerivative) point := hregularizer.const_mul scale
    have hvalue : HasFDerivAt
        (fun other => metricValue (matrixOperatorMap (coefficient other)) (vector other)
          (scale * regularizer other)) (fderiv ℝ scalar point) point := hscalar.hasFDerivAt
    have hoperatorCoercive : ellipticity * ‖vector point‖ ^ 2 ≤
        ⟪matrixOperatorMap (coefficient point) (vector point), vector point⟫ := hcoercive (vector point)
    have hoperatorNorm : ‖matrixOperatorMap (coefficient point)‖ ≤ coefficientBound := hcoefficientNorm
    have hbound := norm_derivative_metricValue_le hoperator hvector hscaled hvalue
      ellipticity coefficientBound (‖matrixOperatorMap‖ * ‖coefficientDerivative‖)
      hellipticity hcoefficientBound
      (mul_nonneg (norm_nonneg matrixOperatorMap) (norm_nonneg coefficientDerivative))
      hoperatorCoercive hoperatorNorm (ContinuousLinearMap.opNorm_comp_le _ _)
    simpa only [norm_smul, Real.norm_eq_abs] using hbound
  · change ‖fderiv ℝ scalar point‖ ≤ _
    rw [fderiv_zero_of_not_differentiableAt hscalar, norm_zero]
    positivity

/-- A bounded normalization scale removes its value from the derivative bound. -/
theorem norm_fderiv_scaled_matrixValue_le_uniform
    {coefficient : TensorField} {point : SpatialPoint}
    {coefficientDerivative : SpatialPoint →L[ℝ] CovariantTensor}
    (hcoefficient : HasFDerivAt coefficient coefficientDerivative point)
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ value : SpatialPoint, ellipticity * ‖value‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hcoefficientNorm : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ coefficientBound)
    {vector : SpatialPoint → SpatialPoint} {regularizer : SpatialPoint → ℝ}
    {vectorDerivative : SpatialPoint →L[ℝ] SpatialPoint}
    {regularizerDerivative : SpatialPoint →L[ℝ] ℝ}
    (hvector : HasFDerivAt vector vectorDerivative point)
    (hregularizer : HasFDerivAt regularizer regularizerDerivative point)
    (scale : ℝ) (hscale : |scale| ≤ 1) :
    ‖fderiv ℝ (fun other => Real.sqrt
        (⟪Elliptic.matrixCLM (coefficient other) (vector other), vector other⟫ +
          (scale * regularizer other) ^ 2)) point‖ ≤
      coefficientBound / Real.sqrt ellipticity * ‖vectorDerivative‖ +
        (‖matrixOperatorMap‖ * ‖coefficientDerivative‖) /
          (2 * Real.sqrt ellipticity) * ‖vector point‖ +
        ‖regularizerDerivative‖ := by
  refine (norm_fderiv_scaled_matrixValue_le hcoefficient ellipticity coefficientBound
    hellipticity hcoefficientBound hcoercive hcoefficientNorm hvector hregularizer scale).trans ?_
  exact add_le_add le_rfl
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hscale (norm_nonneg regularizerDerivative))

end

end JSPPenrose.RegularizedNorm
