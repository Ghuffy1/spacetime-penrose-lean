module

public import JSPPenrose.MetricSourceNormalization
public import Mathlib.Topology.MetricSpace.Holder

/-!
Quantitative continuity of the regularized metric norm under simultaneous
changes of its matrix, vector and scalar regularizer. The constants use
ellipticity and upper bounds, and remain valid when the regularizer
vanishes. The final estimates preserve the supplied modulus of continuity
and apply to the nondivergence source on rescaled exterior balls.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.RegularizedNorm

theorem metricValue_abs_sub_le_coefficient
    (first second : SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint) (regularizer ellipticity : ℝ)
    (hellipticity : 0 < ellipticity)
    (hfirst : ellipticity * ‖vector‖ ^ 2 ≤ ⟪first vector, vector⟫)
    (hsecond : ellipticity * ‖vector‖ ^ 2 ≤ ⟪second vector, vector⟫) :
    |metricValue first vector regularizer - metricValue second vector regularizer| ≤
      ‖first - second‖ / (2 * Real.sqrt ellipticity) * ‖vector‖ := by
  by_cases hzero : vector = 0
  · simp [hzero, metricValue]
  let left := metricValue first vector regularizer
  let right := metricValue second vector regularizer
  have hleft := (metricValue_lower_bounds first vector regularizer ellipticity hellipticity hfirst).1
  have hright := (metricValue_lower_bounds second vector regularizer ellipticity hellipticity hsecond).1
  have hleftNonnegative : 0 ≤ left := Real.sqrt_nonneg _
  have hrightNonnegative : 0 ≤ right := Real.sqrt_nonneg _
  have hleftSquare : left ^ 2 = ⟪first vector, vector⟫ + regularizer ^ 2 :=
    Real.sq_sqrt (add_nonneg
      ((mul_nonneg hellipticity.le (sq_nonneg _)).trans hfirst) (sq_nonneg _))
  have hrightSquare : right ^ 2 = ⟪second vector, vector⟫ + regularizer ^ 2 :=
    Real.sq_sqrt (add_nonneg
      ((mul_nonneg hellipticity.le (sq_nonneg _)).trans hsecond) (sq_nonneg _))
  have hidentity : (left - right) * (left + right) = ⟪(first - second) vector, vector⟫ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_left]
    nlinarith [hleftSquare, hrightSquare]
  have hquadratic : |⟪(first - second) vector, vector⟫| ≤ ‖first - second‖ * ‖vector‖ ^ 2 := by
    have h := (abs_real_inner_le_norm ((first - second) vector) vector).trans
      (mul_le_mul_of_nonneg_right ((first - second).le_opNorm vector) (norm_nonneg vector))
    simpa only [pow_two, mul_assoc] using h
  have hrootPositive : 0 < Real.sqrt ellipticity := Real.sqrt_pos.mpr hellipticity
  have hdenominator : 0 < 2 * Real.sqrt ellipticity := mul_pos (by norm_num) hrootPositive
  have hvector : 0 < ‖vector‖ := norm_pos_iff.mpr hzero
  have hlower : 2 * Real.sqrt ellipticity * ‖vector‖ ≤ left + right := by
    change Real.sqrt ellipticity * ‖vector‖ ≤ left at hleft
    change Real.sqrt ellipticity * ‖vector‖ ≤ right at hright
    linarith
  have hproduct : |left - right| * (2 * Real.sqrt ellipticity * ‖vector‖) ≤
      ‖first - second‖ * ‖vector‖ ^ 2 := by
    calc
      _ ≤ |left - right| * (left + right) :=
        mul_le_mul_of_nonneg_left hlower (abs_nonneg _)
      _ = |(left - right) * (left + right)| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg hleftNonnegative hrightNonnegative)]
      _ ≤ ‖first - second‖ * ‖vector‖ ^ 2 := by
        rw [hidentity]
        exact hquadratic
  have hfactor : ‖first - second‖ * ‖vector‖ ^ 2 =
      (‖first - second‖ / (2 * Real.sqrt ellipticity) * ‖vector‖) *
        (2 * Real.sqrt ellipticity * ‖vector‖) := by
    field_simp [hrootPositive.ne'] <;> ring
  rw [hfactor] at hproduct
  exact (mul_le_mul_iff_left₀ (mul_pos hdenominator hvector)).mp hproduct

theorem metricValue_abs_sub_le_all_arguments
    (first second : SpatialPoint →L[ℝ] SpatialPoint)
    (firstVector secondVector : SpatialPoint)
    (firstRegularizer secondRegularizer ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ coefficientBound)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪first vector, vector⟫)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪second vector, vector⟫)
    (hcoefficient : ‖first‖ ≤ coefficientBound) :
    |metricValue first firstVector firstRegularizer -
        metricValue second secondVector secondRegularizer| ≤
      coefficientBound / Real.sqrt ellipticity * ‖firstVector - secondVector‖ +
        |firstRegularizer - secondRegularizer| +
        ‖first - second‖ / (2 * Real.sqrt ellipticity) * ‖secondVector‖ := by
  have hvector := metricValue_abs_sub_le_vector_regularizer first firstVector secondVector
    firstRegularizer secondRegularizer ellipticity coefficientBound
    hellipticity hbound hfirst hcoefficient
  have hmatrix := metricValue_abs_sub_le_coefficient first second secondVector secondRegularizer
    ellipticity hellipticity (hfirst secondVector) (hsecond secondVector)
  exact (abs_sub_le (metricValue first firstVector firstRegularizer)
    (metricValue first secondVector secondRegularizer)
    (metricValue second secondVector secondRegularizer)).trans (add_le_add hvector hmatrix)

theorem weighted_metricValue_abs_sub_le
    (first second : SpatialPoint →L[ℝ] SpatialPoint)
    (firstVector secondVector : SpatialPoint)
    (firstRegularizer secondRegularizer firstWeight secondWeight firstForcing secondForcing
      ellipticity coefficientBound vectorBound regularizerBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ coefficientBound)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪first vector, vector⟫)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ ⟪second vector, vector⟫)
    (hfirstBound : ‖first‖ ≤ coefficientBound) (hsecondBound : ‖second‖ ≤ coefficientBound)
    (hvectorBound : ‖secondVector‖ ≤ vectorBound)
    (hregularizerBound : |secondRegularizer| ≤ regularizerBound)
    (hweightBound : |firstWeight| ≤ weightBound) :
    |(firstWeight * metricValue first firstVector firstRegularizer + firstForcing) -
        (secondWeight * metricValue second secondVector secondRegularizer + secondForcing)| ≤
      weightBound * (coefficientBound / Real.sqrt ellipticity * ‖firstVector - secondVector‖ +
        |firstRegularizer - secondRegularizer| +
        ‖first - second‖ / (2 * Real.sqrt ellipticity) * vectorBound) +
      |firstWeight - secondWeight| * (Real.sqrt coefficientBound * vectorBound + regularizerBound) +
      |firstForcing - secondForcing| := by
  let firstValue := metricValue first firstVector firstRegularizer
  let secondValue := metricValue second secondVector secondRegularizer
  have hvectorNonnegative : 0 ≤ vectorBound := (norm_nonneg _).trans hvectorBound
  have hregularizerNonnegative : 0 ≤ regularizerBound := (abs_nonneg _).trans hregularizerBound
  have hweightNonnegative : 0 ≤ weightBound := (abs_nonneg _).trans hweightBound
  have hnorm : |firstValue - secondValue| ≤
      coefficientBound / Real.sqrt ellipticity * ‖firstVector - secondVector‖ +
        |firstRegularizer - secondRegularizer| +
        ‖first - second‖ / (2 * Real.sqrt ellipticity) * vectorBound := by
    exact (metricValue_abs_sub_le_all_arguments first second firstVector secondVector
      firstRegularizer secondRegularizer ellipticity coefficientBound
      hellipticity hbound hfirst hsecond hfirstBound).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hvectorBound
          (show 0 ≤ ‖first - second‖ / (2 * Real.sqrt ellipticity) from
            div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))) _)
  have hnormNonnegative : 0 ≤ coefficientBound / Real.sqrt ellipticity * ‖firstVector - secondVector‖ +
      |firstRegularizer - secondRegularizer| +
      ‖first - second‖ / (2 * Real.sqrt ellipticity) * vectorBound := (abs_nonneg _).trans hnorm
  have hsecondNonnegative : 0 ≤ secondValue := Real.sqrt_nonneg _
  have hsecondUpper : secondValue ≤ Real.sqrt coefficientBound * vectorBound + regularizerBound :=
    (metricValue_le_operator_bound second secondVector secondRegularizer coefficientBound
      hbound hsecondBound).trans
        (add_le_add (mul_le_mul_of_nonneg_left hvectorBound (Real.sqrt_nonneg _)) hregularizerBound)
  have hdecompose :
      (firstWeight * firstValue + firstForcing) - (secondWeight * secondValue + secondForcing) =
        firstWeight * (firstValue - secondValue) +
          (firstWeight - secondWeight) * secondValue + (firstForcing - secondForcing) := by ring
  calc
    _ = |firstWeight * (firstValue - secondValue) +
        (firstWeight - secondWeight) * secondValue + (firstForcing - secondForcing)| := by rw [hdecompose]
    _ ≤ |firstWeight * (firstValue - secondValue)| +
        |(firstWeight - secondWeight) * secondValue| + |firstForcing - secondForcing| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = |firstWeight| * |firstValue - secondValue| +
        |firstWeight - secondWeight| * secondValue + |firstForcing - secondForcing| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsecondNonnegative]
    _ ≤ weightBound * (coefficientBound / Real.sqrt ellipticity * ‖firstVector - secondVector‖ +
        |firstRegularizer - secondRegularizer| +
        ‖first - second‖ / (2 * Real.sqrt ellipticity) * vectorBound) +
        |firstWeight - secondWeight| * (Real.sqrt coefficientBound * vectorBound + regularizerBound) +
        |firstForcing - secondForcing| :=
      add_le_add_left (add_le_add
        (mul_le_mul hweightBound hnorm (abs_nonneg _) hweightNonnegative)
        (mul_le_mul_of_nonneg_left hsecondUpper (abs_nonneg _))) _

theorem weighted_metricValue_modulus_bound
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint → SpatialPoint) (regularizer weight forcing : SpatialPoint → ℝ)
    (ellipticity coefficientBound vectorBound regularizerBound weightBound
      coefficientModulus vectorModulus regularizerModulus weightModulus forcingModulus : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ coefficientBound)
    (hcoefficientModulus : 0 ≤ coefficientModulus)
    (hvectorModulus : 0 ≤ vectorModulus) (hregularizerModulus : 0 ≤ regularizerModulus)
    (hweightModulus : 0 ≤ weightModulus) (hforcingModulus : 0 ≤ forcingModulus)
    (first second : SpatialPoint) (modulus : ℝ) (hmodulus : 0 ≤ modulus)
    (hfirst : ∀ v, ellipticity * ‖v‖ ^ 2 ≤ ⟪coefficient first v, v⟫)
    (hsecond : ∀ v, ellipticity * ‖v‖ ^ 2 ≤ ⟪coefficient second v, v⟫)
    (hfirstBound : ‖coefficient first‖ ≤ coefficientBound)
    (hsecondBound : ‖coefficient second‖ ≤ coefficientBound)
    (hvectorBound : ‖vector second‖ ≤ vectorBound)
    (hregularizerBound : |regularizer second| ≤ regularizerBound)
    (hweightBound : |weight first| ≤ weightBound)
    (hcoefficientDifference : ‖coefficient first - coefficient second‖ ≤ coefficientModulus * modulus)
    (hvectorDifference : ‖vector first - vector second‖ ≤ vectorModulus * modulus)
    (hregularizerDifference : |regularizer first - regularizer second| ≤ regularizerModulus * modulus)
    (hweightDifference : |weight first - weight second| ≤ weightModulus * modulus)
    (hforcingDifference : |forcing first - forcing second| ≤ forcingModulus * modulus) :
    |(weight first * metricValue (coefficient first) (vector first) (regularizer first) + forcing first) -
        (weight second * metricValue (coefficient second) (vector second) (regularizer second) + forcing second)| ≤
      (weightBound * (coefficientBound / Real.sqrt ellipticity * vectorModulus + regularizerModulus +
          coefficientModulus / (2 * Real.sqrt ellipticity) * vectorBound) +
        weightModulus * (Real.sqrt coefficientBound * vectorBound + regularizerBound) + forcingModulus) * modulus := by
  have hvectorNonnegative : 0 ≤ vectorBound := (norm_nonneg _).trans hvectorBound
  have hregularizerNonnegative : 0 ≤ regularizerBound := (abs_nonneg _).trans hregularizerBound
  have hweightNonnegative : 0 ≤ weightBound := (abs_nonneg _).trans hweightBound
  have hnormTerm : coefficientBound / Real.sqrt ellipticity * ‖vector first - vector second‖ +
      |regularizer first - regularizer second| +
      ‖coefficient first - coefficient second‖ / (2 * Real.sqrt ellipticity) * vectorBound ≤
        (coefficientBound / Real.sqrt ellipticity * vectorModulus + regularizerModulus +
          coefficientModulus / (2 * Real.sqrt ellipticity) * vectorBound) * modulus := by
    calc
      _ ≤ coefficientBound / Real.sqrt ellipticity * (vectorModulus * modulus) +
          regularizerModulus * modulus +
          (coefficientModulus * modulus) / (2 * Real.sqrt ellipticity) * vectorBound := by
        gcongr
      _ = _ := by ring
  calc
    _ ≤ weightBound * (coefficientBound / Real.sqrt ellipticity * ‖vector first - vector second‖ +
        |regularizer first - regularizer second| +
        ‖coefficient first - coefficient second‖ / (2 * Real.sqrt ellipticity) * vectorBound) +
        |weight first - weight second| * (Real.sqrt coefficientBound * vectorBound + regularizerBound) +
        |forcing first - forcing second| :=
      weighted_metricValue_abs_sub_le (coefficient first) (coefficient second)
        (vector first) (vector second) (regularizer first) (regularizer second)
        (weight first) (weight second) (forcing first) (forcing second)
        ellipticity coefficientBound vectorBound regularizerBound weightBound
        hellipticity hbound hfirst hsecond hfirstBound hsecondBound hvectorBound hregularizerBound hweightBound
    _ ≤ weightBound * ((coefficientBound / Real.sqrt ellipticity * vectorModulus + regularizerModulus +
          coefficientModulus / (2 * Real.sqrt ellipticity) * vectorBound) * modulus) +
        (weightModulus * modulus) * (Real.sqrt coefficientBound * vectorBound + regularizerBound) +
        forcingModulus * modulus := by
      gcongr
    _ = _ := by ring

theorem weighted_metricValue_holderOnWith
    {region : Set SpatialPoint}
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (vector : SpatialPoint → SpatialPoint) (regularizer weight forcing : SpatialPoint → ℝ)
    (exponent coefficientModulus vectorModulus regularizerModulus weightModulus forcingModulus : ℝ≥0)
    (ellipticity coefficientBound vectorBound regularizerBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ coefficientBound)
    (hvectorBound : 0 ≤ vectorBound) (hregularizerBound : 0 ≤ regularizerBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoercive : ∀ point ∈ region, ∀ v,
      ellipticity * ‖v‖ ^ 2 ≤ ⟪coefficient point v, v⟫)
    (hcoefficient : ∀ point ∈ region, ‖coefficient point‖ ≤ coefficientBound)
    (hvector : ∀ point ∈ region, ‖vector point‖ ≤ vectorBound)
    (hregularizer : ∀ point ∈ region, |regularizer point| ≤ regularizerBound)
    (hweight : ∀ point ∈ region, |weight point| ≤ weightBound)
    (hcoefficientHolder : HolderOnWith coefficientModulus exponent coefficient region)
    (hvectorHolder : HolderOnWith vectorModulus exponent vector region)
    (hregularizerHolder : HolderOnWith regularizerModulus exponent regularizer region)
    (hweightHolder : HolderOnWith weightModulus exponent weight region)
    (hforcingHolder : HolderOnWith forcingModulus exponent forcing region) :
    HolderOnWith (Real.toNNReal
      (weightBound * (coefficientBound / Real.sqrt ellipticity * vectorModulus + regularizerModulus +
          (coefficientModulus : ℝ) / (2 * Real.sqrt ellipticity) * vectorBound) +
        weightModulus * (Real.sqrt coefficientBound * vectorBound + regularizerBound) + forcingModulus))
      exponent (fun point => weight point * metricValue (coefficient point)
        (vector point) (regularizer point) + forcing point) region := by
  let constant : ℝ := weightBound *
    (coefficientBound / Real.sqrt ellipticity * vectorModulus + regularizerModulus +
      (coefficientModulus : ℝ) / (2 * Real.sqrt ellipticity) * vectorBound) +
    weightModulus * (Real.sqrt coefficientBound * vectorBound + regularizerBound) + forcingModulus
  have hconstant : 0 ≤ constant := by dsimp only [constant]; positivity
  intro first hfirst second hsecond
  have hcoefficientDifference : ‖coefficient first - coefficient second‖ ≤
      (coefficientModulus : ℝ) * dist first second ^ (exponent : ℝ) := by
    simpa only [dist_eq_norm] using hcoefficientHolder.dist_le hfirst hsecond
  have hvectorDifference : ‖vector first - vector second‖ ≤
      (vectorModulus : ℝ) * dist first second ^ (exponent : ℝ) := by
    simpa only [dist_eq_norm] using hvectorHolder.dist_le hfirst hsecond
  have hregularizerDifference : |regularizer first - regularizer second| ≤
      (regularizerModulus : ℝ) * dist first second ^ (exponent : ℝ) := by
    simpa only [Real.dist_eq] using hregularizerHolder.dist_le hfirst hsecond
  have hweightDifference : |weight first - weight second| ≤
      (weightModulus : ℝ) * dist first second ^ (exponent : ℝ) := by
    simpa only [Real.dist_eq] using hweightHolder.dist_le hfirst hsecond
  have hforcingDifference : |forcing first - forcing second| ≤
      (forcingModulus : ℝ) * dist first second ^ (exponent : ℝ) := by
    simpa only [Real.dist_eq] using hforcingHolder.dist_le hfirst hsecond
  have h := weighted_metricValue_modulus_bound coefficient vector regularizer weight forcing
    ellipticity coefficientBound vectorBound regularizerBound weightBound
    coefficientModulus vectorModulus regularizerModulus weightModulus forcingModulus
    hellipticity hbound coefficientModulus.coe_nonneg vectorModulus.coe_nonneg regularizerModulus.coe_nonneg
    weightModulus.coe_nonneg forcingModulus.coe_nonneg first second
    (dist first second ^ (exponent : ℝ)) (Real.rpow_nonneg dist_nonneg _)
    (hcoercive first hfirst) (hcoercive second hsecond) (hcoefficient first hfirst)
    (hcoefficient second hsecond) (hvector second hsecond) (hregularizer second hsecond)
    (hweight first hfirst) hcoefficientDifference hvectorDifference hregularizerDifference
    hweightDifference hforcingDifference
  have hdist : dist (weight first * metricValue (coefficient first) (vector first) (regularizer first) + forcing first)
      (weight second * metricValue (coefficient second) (vector second) (regularizer second) + forcing second) ≤
      constant * dist first second ^ (exponent : ℝ) := by
    simpa only [Real.dist_eq, constant] using h
  have hennreal := ENNReal.ofReal_le_ofReal hdist
  rw [ENNReal.ofReal_mul hconstant,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg exponent.coe_nonneg,
    ← edist_dist, ← edist_dist] at hennreal
  change _ ≤ (Real.toNNReal constant : ℝ≥0∞) * _
  simpa only [ENNReal.ofReal] using hennreal

end JSPPenrose.RegularizedNorm
