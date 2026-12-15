module

public import JSPPenrose.JangPrincipal
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The coordinate graph flux uses the positive inverse metric as a linear
operator. Its derivative and monotonicity hold for arbitrary vectors.
The coefficient perturbation bound grows linearly in the vector norm,
which is the spatial commutator bound needed by weak difference quotients.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Jang

noncomputable section

open Set
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def coefficientWeight (coefficient : V →L[ℝ] V) (vector : V) : ℝ :=
  Real.sqrt (1 + inner ℝ (coefficient vector) vector)

def coefficientFlux (coefficient : V →L[ℝ] V) (vector : V) : V :=
  (coefficientWeight coefficient vector)⁻¹ • coefficient vector

def coefficientPrincipal (coefficient : V →L[ℝ] V) (vector : V) : V →L[ℝ] V :=
  (coefficientWeight coefficient vector)⁻¹ • coefficient -
    ((coefficientWeight coefficient vector) ^ 3)⁻¹ •
      (innerSL ℝ (coefficient vector)).smulRight (coefficient vector)

theorem coefficientWeight_pos (coefficient : V →L[ℝ] V)
    (hpositive : ∀ vector, 0 ≤ inner ℝ (coefficient vector) vector) (vector : V) :
    0 < coefficientWeight coefficient vector :=
  Real.sqrt_pos.mpr (by linarith [hpositive vector])

theorem coefficientWeight_sq (coefficient : V →L[ℝ] V)
    (hpositive : ∀ vector, 0 ≤ inner ℝ (coefficient vector) vector) (vector : V) :
    coefficientWeight coefficient vector ^ 2 = 1 + inner ℝ (coefficient vector) vector :=
  Real.sq_sqrt (by linarith [hpositive vector])

theorem one_le_coefficientWeight (coefficient : V →L[ℝ] V)
    (hpositive : ∀ vector, 0 ≤ inner ℝ (coefficient vector) vector) (vector : V) :
    1 ≤ coefficientWeight coefficient vector := by
  have hsquare := coefficientWeight_sq coefficient hpositive vector
  have hweight := coefficientWeight_pos coefficient hpositive vector
  nlinarith [hpositive vector]

theorem coefficient_cauchy_schwarz
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (first second : V) :
    (inner ℝ (coefficient first) second) ^ 2 ≤
      inner ℝ (coefficient first) first * inner ℝ (coefficient second) second := by
  by_cases hfirst : first = 0
  · simp only [hfirst, map_zero, inner_zero_left, inner_zero_right, zero_pow two_ne_zero, zero_mul, le_refl]
  let square := inner ℝ (coefficient first) first
  let cross := inner ℝ (coefficient first) second
  have hsquare : 0 < square :=
    (mul_pos hellipticity (sq_pos_of_pos (norm_pos_iff.mpr hfirst))).trans_le (hcoercive first)
  have hnonnegative : 0 ≤ inner ℝ (coefficient (cross • first - square • second))
      (cross • first - square • second) :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive _)
  have hcommute : inner ℝ (coefficient second) first = cross := by
    calc
      _ = inner ℝ second (coefficient first) := hsymmetric second first
      _ = _ := real_inner_comm _ _
  have hexpand : inner ℝ (coefficient (cross • first - square • second))
      (cross • first - square • second) =
      square * (square * inner ℝ (coefficient second) second - cross ^ 2) := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hcommute]
    dsimp only [square, cross]
    ring
  rw [hexpand] at hnonnegative
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hsquare).mp hnonnegative)

theorem hasFDerivAt_coefficientFlux
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (hpositive : ∀ vector, 0 ≤ inner ℝ (coefficient vector) vector) (vector : V) :
    HasFDerivAt (coefficientFlux coefficient) (coefficientPrincipal coefficient vector) vector := by
  have hquadratic : HasFDerivAt (fun other => 1 + inner ℝ (coefficient other) other)
      (2 • innerSL ℝ (coefficient vector)) vector := by
    apply ((coefficient.hasFDerivAt.inner ℝ (hasFDerivAt_id vector)).const_add 1).congr_fderiv
    ext direction
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, innerSL_apply_apply, id_eq, two_smul]
    rw [hsymmetric.apply_clm direction vector, real_inner_comm direction (coefficient vector)]
  have hweight := hquadratic.sqrt (by linarith [hpositive vector] :
    (1 : ℝ) + inner ℝ (coefficient vector) vector ≠ 0)
  have hinverse := (hasDerivAt_inv (coefficientWeight_pos coefficient hpositive vector).ne').comp_hasFDerivAt
    vector hweight
  have hproduct := hinverse.smul coefficient.hasFDerivAt
  change HasFDerivAt (coefficientFlux coefficient) _ vector at hproduct
  apply hproduct.congr_fderiv
  ext direction
  simp only [Function.comp_apply, coefficientPrincipal, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  change (coefficientWeight coefficient vector)⁻¹ • coefficient direction +
      (-((coefficientWeight coefficient vector) ^ 2)⁻¹ *
        ((1 / (2 * coefficientWeight coefficient vector)) *
          (2 * inner ℝ (coefficient vector) direction))) •
            coefficient vector =
      (coefficientWeight coefficient vector)⁻¹ • coefficient direction -
        ((coefficientWeight coefficient vector) ^ 3)⁻¹ •
          (inner ℝ (coefficient vector) direction • coefficient vector)
  have hscalar : -((coefficientWeight coefficient vector) ^ 2)⁻¹ *
      ((1 / (2 * coefficientWeight coefficient vector)) *
        (2 * inner ℝ (coefficient vector) direction)) =
      -((coefficientWeight coefficient vector) ^ 3)⁻¹ * inner ℝ (coefficient vector) direction := by
    field_simp [(coefficientWeight_pos coefficient hpositive vector).ne']
  rw [hscalar, neg_mul, neg_smul, smul_smul, sub_eq_add_neg]

theorem coefficientPrincipal_nonnegative
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (vector direction : V) :
    0 ≤ inner ℝ (coefficientPrincipal coefficient vector direction) direction := by
  have hpositive (other : V) : 0 ≤ inner ℝ (coefficient other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive other)
  have hcauchy := coefficient_cauchy_schwarz coefficient hsymmetric ellipticity hellipticity hcoercive vector direction
  have hsquare := coefficientWeight_sq coefficient hpositive vector
  have hweight := coefficientWeight_pos coefficient hpositive vector
  have hrewrite : inner ℝ (coefficientPrincipal coefficient vector direction) direction =
      ((coefficientWeight coefficient vector) ^ 2 * inner ℝ (coefficient direction) direction -
        (inner ℝ (coefficient vector) direction) ^ 2) / (coefficientWeight coefficient vector) ^ 3 := by
    simp only [coefficientPrincipal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left]
    field_simp [hweight.ne']
  rw [hrewrite]
  apply div_nonneg _ (pow_pos hweight 3).le
  nlinarith [hpositive direction]

theorem coefficientFlux_monotone
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (first second : V) :
    0 ≤ inner ℝ (coefficientFlux coefficient first - coefficientFlux coefficient second) (first - second) := by
  have hpositive (other : V) : 0 ≤ inner ℝ (coefficient other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive other)
  let direction := first - second
  let path : ℝ → V := fun time => second + time • direction
  have hpath (time : ℝ) : HasDerivAt path direction time := by
    simpa only [path, id_eq, one_smul] using!
      ((hasDerivAt_id time).smul_const direction).const_add second
  have hflux (time : ℝ) : HasDerivAt (fun time => coefficientFlux coefficient (path time))
      (coefficientPrincipal coefficient (path time) direction) time :=
    (hasFDerivAt_coefficientFlux coefficient hsymmetric hpositive (path time)).comp_hasDerivAt time (hpath time)
  have hscalar (time : ℝ) : HasDerivAt (fun time => inner ℝ (coefficientFlux coefficient (path time)) direction)
      (inner ℝ (coefficientPrincipal coefficient (path time) direction) direction) time := by
    simpa only [inner_zero_right, zero_add] using (hflux time).inner ℝ (hasDerivAt_const time direction)
  have hmonotone := monotone_of_hasDerivAt_nonneg hscalar (fun time =>
    coefficientPrincipal_nonnegative coefficient hsymmetric ellipticity hellipticity hcoercive _ _)
  have h := hmonotone (show (0 : ℝ) ≤ 1 by norm_num)
  have hzero : path 0 = second := by simp only [path, zero_smul, add_zero]
  have hone : path 1 = first := by simp only [path, direction, one_smul]; abel
  change inner ℝ (coefficientFlux coefficient (path 0)) direction ≤
    inner ℝ (coefficientFlux coefficient (path 1)) direction at h
  rw [hzero, hone] at h
  simpa only [inner_sub_left] using sub_nonneg.mpr h

def viscousCoefficientFlux (coefficient : V →L[ℝ] V) (viscosity : ℝ) (vector : V) : V :=
  coefficientFlux coefficient vector + viscosity • coefficient vector

theorem viscousCoefficientFlux_strongly_monotone
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (viscosity : ℝ) (hviscosity : 0 ≤ viscosity) (first second : V) :
    viscosity * ellipticity * ‖first - second‖ ^ 2 ≤
      inner ℝ (viscousCoefficientFlux coefficient viscosity first -
        viscousCoefficientFlux coefficient viscosity second) (first - second) := by
  have hflux := coefficientFlux_monotone coefficient hsymmetric ellipticity hellipticity hcoercive first second
  have hlinear := mul_le_mul_of_nonneg_left (hcoercive (first - second)) hviscosity
  have hsplit : viscousCoefficientFlux coefficient viscosity first -
      viscousCoefficientFlux coefficient viscosity second =
      coefficientFlux coefficient first - coefficientFlux coefficient second +
        viscosity • coefficient (first - second) := by
    simp only [viscousCoefficientFlux, map_sub, smul_sub]
    abel
  rw [hsplit, inner_add_left, real_inner_smul_left]
  nlinarith

theorem coefficientFlux_norm_le
    (coefficient : V →L[ℝ] V)
    (hpositive : ∀ vector, 0 ≤ inner ℝ (coefficient vector) vector) (vector : V) :
    ‖coefficientFlux coefficient vector‖ ≤ ‖coefficient‖ * ‖vector‖ := by
  rw [coefficientFlux, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (coefficientWeight_pos coefficient hpositive vector))]
  have hinverse : (coefficientWeight coefficient vector)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_coefficientWeight coefficient hpositive vector)
  exact (mul_le_of_le_one_left (norm_nonneg _) hinverse).trans (coefficient.le_opNorm vector)

private theorem inverse_weight_difference_le
    (first second : V →L[ℝ] V) (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (first vector) vector)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (second vector) vector)
    (vector : V) :
    |(coefficientWeight first vector)⁻¹ - (coefficientWeight second vector)⁻¹| ≤
      ‖first - second‖ / ellipticity := by
  have hfirstPositive (other : V) : 0 ≤ inner ℝ (first other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hfirst other)
  have hsecondPositive (other : V) : 0 ≤ inner ℝ (second other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hsecond other)
  let firstWeight := coefficientWeight first vector
  let secondWeight := coefficientWeight second vector
  have hfirstWeight : 0 < firstWeight := coefficientWeight_pos first hfirstPositive vector
  have hsecondWeight : 0 < secondWeight := coefficientWeight_pos second hsecondPositive vector
  have hfirstOne : 1 ≤ firstWeight := one_le_coefficientWeight first hfirstPositive vector
  have hsecondOne : 1 ≤ secondWeight := one_le_coefficientWeight second hsecondPositive vector
  have hfirstSquare := coefficientWeight_sq first hfirstPositive vector
  have hsecondSquare := coefficientWeight_sq second hsecondPositive vector
  have hproduct : ellipticity * ‖vector‖ ^ 2 ≤ firstWeight * secondWeight := by
    have hroot : 0 ≤ Real.sqrt ellipticity * ‖vector‖ := by positivity
    have hrootSquare : (Real.sqrt ellipticity * ‖vector‖) ^ 2 = ellipticity * ‖vector‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hellipticity.le]
    have hrootFirst : Real.sqrt ellipticity * ‖vector‖ ≤ firstWeight := by
      apply (sq_le_sq₀ hroot hfirstWeight.le).mp
      rw [hrootSquare]
      exact (hfirst vector).trans (by linarith)
    have hrootSecond : Real.sqrt ellipticity * ‖vector‖ ≤ secondWeight := by
      apply (sq_le_sq₀ hroot hsecondWeight.le).mp
      rw [hrootSquare]
      exact (hsecond vector).trans (by linarith)
    have h := mul_le_mul hrootFirst hrootSecond hroot hfirstWeight.le
    nlinarith [hrootSquare]
  have hquadratic : |inner ℝ (first vector) vector - inner ℝ (second vector) vector| ≤
      ‖first - second‖ * ‖vector‖ ^ 2 := by
    rw [← inner_sub_left, ← ContinuousLinearMap.sub_apply]
    exact (abs_real_inner_le_norm _ _).trans (by
      have h := mul_le_mul_of_nonneg_right ((first - second).le_opNorm vector) (norm_nonneg vector)
      simpa only [pow_two, mul_assoc] using h)
  have hweightDifference : |firstWeight - secondWeight| * (firstWeight + secondWeight) ≤
      ‖first - second‖ * ‖vector‖ ^ 2 := by
    have hequal : (firstWeight - secondWeight) * (firstWeight + secondWeight) =
        inner ℝ (first vector) vector - inner ℝ (second vector) vector := by
      dsimp only [firstWeight, secondWeight]
      nlinarith [hfirstSquare, hsecondSquare]
    rw [← hequal, abs_mul, abs_of_pos (add_pos hfirstWeight hsecondWeight)] at hquadratic
    exact hquadratic
  have hscaled : ellipticity * |firstWeight - secondWeight| ≤
      ‖first - second‖ * (firstWeight * secondWeight) := by
    have hsum : 1 ≤ firstWeight + secondWeight := by linarith
    calc
      _ ≤ ellipticity * (|firstWeight - secondWeight| * (firstWeight + secondWeight)) := by
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (abs_nonneg _) hsum) hellipticity.le
      _ ≤ ellipticity * (‖first - second‖ * ‖vector‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hweightDifference hellipticity.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hproduct (norm_nonneg (first - second))]
  have hinverseIdentity : |firstWeight⁻¹ - secondWeight⁻¹| =
      |firstWeight - secondWeight| / (firstWeight * secondWeight) := by
    have hequal : firstWeight⁻¹ - secondWeight⁻¹ =
        -(firstWeight - secondWeight) / (firstWeight * secondWeight) := by
      field_simp [hfirstWeight.ne', hsecondWeight.ne']
      ring
    rw [hequal, abs_div, abs_neg, abs_of_pos (mul_pos hfirstWeight hsecondWeight)]
  change |firstWeight⁻¹ - secondWeight⁻¹| ≤ _
  rw [hinverseIdentity]
  apply (div_le_div_iff₀ (mul_pos hfirstWeight hsecondWeight) hellipticity).mpr
  nlinarith [hscaled]

theorem coefficientFlux_coefficient_difference
    (first second : V →L[ℝ] V) (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (first vector) vector)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (second vector) vector)
    (vector : V) :
    ‖coefficientFlux first vector - coefficientFlux second vector‖ ≤
      (1 + ‖second‖ / ellipticity) * ‖first - second‖ * ‖vector‖ := by
  have hpositive (other : V) : 0 ≤ inner ℝ (first other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hfirst other)
  have hinverse := inverse_weight_difference_le first second ellipticity hellipticity hfirst hsecond vector
  have hsplit : coefficientFlux first vector - coefficientFlux second vector =
      (coefficientWeight first vector)⁻¹ • ((first - second) vector) +
        ((coefficientWeight first vector)⁻¹ - (coefficientWeight second vector)⁻¹) • second vector := by
    simp only [coefficientFlux, ContinuousLinearMap.sub_apply, smul_sub, sub_smul]
    abel
  rw [hsplit]
  have hfirstTerm : ‖(coefficientWeight first vector)⁻¹ • ((first - second) vector)‖ ≤
      ‖first - second‖ * ‖vector‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (coefficientWeight_pos first hpositive vector))]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_coefficientWeight first hpositive vector))).trans
        ((first - second).le_opNorm vector)
  have hsecondTerm : ‖((coefficientWeight first vector)⁻¹ -
      (coefficientWeight second vector)⁻¹) • second vector‖ ≤
      (‖first - second‖ / ellipticity) * (‖second‖ * ‖vector‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hinverse (second.le_opNorm vector) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖(coefficientWeight first vector)⁻¹ • ((first - second) vector)‖ +
        ‖((coefficientWeight first vector)⁻¹ - (coefficientWeight second vector)⁻¹) • second vector‖ :=
      norm_add_le _ _
    _ ≤ ‖first - second‖ * ‖vector‖ +
        (‖first - second‖ / ellipticity) * (‖second‖ * ‖vector‖) := add_le_add hfirstTerm hsecondTerm
    _ = _ := by ring

theorem viscousCoefficientFlux_coefficient_difference
    (first second : V →L[ℝ] V) (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (first vector) vector)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (second vector) vector)
    (viscosity : ℝ) (vector : V) :
    ‖viscousCoefficientFlux first viscosity vector - viscousCoefficientFlux second viscosity vector‖ ≤
      (1 + ‖second‖ / ellipticity + |viscosity|) * ‖first - second‖ * ‖vector‖ := by
  have hflux := coefficientFlux_coefficient_difference first second ellipticity hellipticity hfirst hsecond vector
  have hsplit : viscousCoefficientFlux first viscosity vector - viscousCoefficientFlux second viscosity vector =
      coefficientFlux first vector - coefficientFlux second vector + viscosity • ((first - second) vector) := by
    simp only [viscousCoefficientFlux, ContinuousLinearMap.sub_apply, smul_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖coefficientFlux first vector - coefficientFlux second vector‖ +
        ‖viscosity • ((first - second) vector)‖ := norm_add_le _ _
    _ ≤ (1 + ‖second‖ / ellipticity) * ‖first - second‖ * ‖vector‖ +
        |viscosity| * (‖first - second‖ * ‖vector‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hflux (mul_le_mul_of_nonneg_left ((first - second).le_opNorm vector) (abs_nonneg _))
    _ = _ := by ring

theorem coefficientPrincipal_norm_bound
    (coefficient : V →L[ℝ] V) (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (vector : V) :
    ‖coefficientPrincipal coefficient vector‖ ≤ ‖coefficient‖ + ‖coefficient‖ ^ 2 / ellipticity := by
  have hpositive (other : V) : 0 ≤ inner ℝ (coefficient other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive other)
  let weight := coefficientWeight coefficient vector
  have hweight : 0 < weight := coefficientWeight_pos coefficient hpositive vector
  have hone : 1 ≤ weight := one_le_coefficientWeight coefficient hpositive vector
  have hsquare := coefficientWeight_sq coefficient hpositive vector
  have hratio : (weight ^ 3)⁻¹ * ‖vector‖ ^ 2 ≤ ellipticity⁻¹ := by
    have hcubic : weight ^ 2 ≤ weight ^ 3 := by
      calc
        weight ^ 2 = weight ^ 2 * 1 := (mul_one _).symm
        _ ≤ weight ^ 2 * weight := mul_le_mul_of_nonneg_left hone (sq_nonneg _)
        _ = weight ^ 3 := by ring
    have hquadratic : ellipticity * ‖vector‖ ^ 2 ≤ weight ^ 3 := by
      exact (hcoercive vector).trans ((by dsimp only [weight]; linarith :
        inner ℝ (coefficient vector) vector ≤ weight ^ 2).trans hcubic)
    have h : ‖vector‖ ^ 2 / weight ^ 3 ≤ (1 : ℝ) / ellipticity :=
      (div_le_div_iff₀ (pow_pos hweight 3) hellipticity).mpr (by nlinarith only [hquadratic])
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using h
  have hvector : ‖coefficient vector‖ ^ 2 ≤ ‖coefficient‖ ^ 2 * ‖vector‖ ^ 2 := by
    have h := coefficient.le_opNorm vector
    nlinarith [norm_nonneg (coefficient vector), mul_nonneg (norm_nonneg coefficient) (norm_nonneg vector)]
  calc
    ‖coefficientPrincipal coefficient vector‖ ≤ ‖weight⁻¹ • coefficient‖ +
        ‖(weight ^ 3)⁻¹ • (innerSL ℝ (coefficient vector)).smulRight (coefficient vector)‖ :=
      norm_sub_le _ _
    _ = weight⁻¹ * ‖coefficient‖ + (weight ^ 3)⁻¹ * ‖coefficient vector‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hweight), abs_of_pos (inv_pos.mpr (pow_pos hweight 3)),
        ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      ring
    _ ≤ ‖coefficient‖ + ‖coefficient‖ ^ 2 * ellipticity⁻¹ := by
      apply add_le_add
      · exact mul_le_of_le_one_left (norm_nonneg coefficient) (inv_le_one_of_one_le₀ hone)
      · calc
          _ ≤ (weight ^ 3)⁻¹ * (‖coefficient‖ ^ 2 * ‖vector‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hvector (inv_nonneg.mpr (pow_nonneg hweight.le 3))
          _ = ‖coefficient‖ ^ 2 * ((weight ^ 3)⁻¹ * ‖vector‖ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]

theorem coefficientFlux_lipschitz
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector) :
    LipschitzWith ⟨‖coefficient‖ + ‖coefficient‖ ^ 2 / ellipticity, by positivity⟩
      (coefficientFlux coefficient) := by
  have hpositive (other : V) : 0 ≤ inner ℝ (coefficient other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive other)
  rw [← lipschitzOnWith_univ]
  apply convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun vector _ => (hasFDerivAt_coefficientFlux coefficient hsymmetric hpositive vector).hasFDerivWithinAt)
  intro vector _
  exact_mod_cast coefficientPrincipal_norm_bound coefficient ellipticity hellipticity hcoercive vector

def weightedViscousCoefficientFlux
    (density : ℝ) (coefficient : V →L[ℝ] V) (viscosity : ℝ) (vector : V) : V :=
  density • viscousCoefficientFlux coefficient viscosity vector

theorem weightedViscousCoefficientFlux_monotone
    (density : ℝ) (hdensity : 0 ≤ density)
    (coefficient : V →L[ℝ] V) (hsymmetric : coefficient.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (viscosity : ℝ) (hviscosity : 0 ≤ viscosity) (first second : V) :
    density * viscosity * ellipticity * ‖first - second‖ ^ 2 ≤
      inner ℝ (weightedViscousCoefficientFlux density coefficient viscosity first -
        weightedViscousCoefficientFlux density coefficient viscosity second) (first - second) := by
  have h := mul_le_mul_of_nonneg_left
    (viscousCoefficientFlux_strongly_monotone coefficient hsymmetric ellipticity hellipticity
      hcoercive viscosity hviscosity first second) hdensity
  simpa only [weightedViscousCoefficientFlux, ← smul_sub, real_inner_smul_left, mul_assoc] using h

theorem weightedViscousCoefficientFlux_spatial_difference
    (firstDensity secondDensity : ℝ) (first second : V →L[ℝ] V)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (first vector) vector)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (second vector) vector)
    (viscosity : ℝ) (vector : V) :
    ‖weightedViscousCoefficientFlux firstDensity first viscosity vector -
        weightedViscousCoefficientFlux secondDensity second viscosity vector‖ ≤
      (|firstDensity| * (1 + ‖second‖ / ellipticity + |viscosity|) * ‖first - second‖ +
        |firstDensity - secondDensity| * (1 + |viscosity|) * ‖second‖) * ‖vector‖ := by
  have hsecondPositive (other : V) : 0 ≤ inner ℝ (second other) other :=
    (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hsecond other)
  have hspatial := viscousCoefficientFlux_coefficient_difference first second ellipticity hellipticity
    hfirst hsecond viscosity vector
  have hnorm : ‖viscousCoefficientFlux second viscosity vector‖ ≤
      (1 + |viscosity|) * ‖second‖ * ‖vector‖ := by
    calc
      _ ≤ ‖coefficientFlux second vector‖ + ‖viscosity • second vector‖ := norm_add_le _ _
      _ ≤ ‖second‖ * ‖vector‖ + |viscosity| * (‖second‖ * ‖vector‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (coefficientFlux_norm_le second hsecondPositive vector)
          (mul_le_mul_of_nonneg_left (second.le_opNorm vector) (abs_nonneg _))
      _ = _ := by ring
  have hsplit : weightedViscousCoefficientFlux firstDensity first viscosity vector -
      weightedViscousCoefficientFlux secondDensity second viscosity vector =
      firstDensity • (viscousCoefficientFlux first viscosity vector - viscousCoefficientFlux second viscosity vector) +
        (firstDensity - secondDensity) • viscousCoefficientFlux second viscosity vector := by
    simp only [weightedViscousCoefficientFlux, smul_sub, sub_smul]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖firstDensity • (viscousCoefficientFlux first viscosity vector -
        viscousCoefficientFlux second viscosity vector)‖ +
          ‖(firstDensity - secondDensity) • viscousCoefficientFlux second viscosity vector‖ := norm_add_le _ _
    _ ≤ |firstDensity| * ((1 + ‖second‖ / ellipticity + |viscosity|) * ‖first - second‖ * ‖vector‖) +
        |firstDensity - secondDensity| * ((1 + |viscosity|) * ‖second‖ * ‖vector‖) := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left hspatial (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _))
    _ = _ := by ring

theorem weightedViscousCoefficientFlux_two_point_coercivity
    (firstDensity secondDensity : ℝ) (hfirstDensity : 0 ≤ firstDensity)
    (first second : V →L[ℝ] V) (hfirstSymmetric : first.IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hfirst : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (first vector) vector)
    (hsecond : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (second vector) vector)
    (viscosity : ℝ) (hviscosity : 0 ≤ viscosity) (firstVector secondVector : V) :
    firstDensity * viscosity * ellipticity * ‖firstVector - secondVector‖ ^ 2 ≤
      inner ℝ (weightedViscousCoefficientFlux firstDensity first viscosity firstVector -
        weightedViscousCoefficientFlux secondDensity second viscosity secondVector)
        (firstVector - secondVector) +
      (|firstDensity| * (1 + ‖second‖ / ellipticity + |viscosity|) * ‖first - second‖ +
        |firstDensity - secondDensity| * (1 + |viscosity|) * ‖second‖) *
          ‖secondVector‖ * ‖firstVector - secondVector‖ := by
  let principalDifference := weightedViscousCoefficientFlux firstDensity first viscosity firstVector -
    weightedViscousCoefficientFlux firstDensity first viscosity secondVector
  let spatialDifference := weightedViscousCoefficientFlux firstDensity first viscosity secondVector -
    weightedViscousCoefficientFlux secondDensity second viscosity secondVector
  have hmonotone := weightedViscousCoefficientFlux_monotone firstDensity hfirstDensity
    first hfirstSymmetric ellipticity hellipticity hfirst viscosity hviscosity firstVector secondVector
  have hspatial := weightedViscousCoefficientFlux_spatial_difference firstDensity secondDensity
    first second ellipticity hellipticity hfirst hsecond viscosity secondVector
  have herror : -inner ℝ spatialDifference (firstVector - secondVector) ≤
      (|firstDensity| * (1 + ‖second‖ / ellipticity + |viscosity|) * ‖first - second‖ +
        |firstDensity - secondDensity| * (1 + |viscosity|) * ‖second‖) *
          ‖secondVector‖ * ‖firstVector - secondVector‖ := by
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hspatial (norm_nonneg _)))
  have hsplit : weightedViscousCoefficientFlux firstDensity first viscosity firstVector -
      weightedViscousCoefficientFlux secondDensity second viscosity secondVector =
      principalDifference + spatialDifference := by
    dsimp only [principalDifference, spatialDifference]
    abel
  rw [hsplit, inner_add_left]
  change _ ≤ inner ℝ principalDifference _ + inner ℝ spatialDifference _ + _
  change _ ≤ inner ℝ principalDifference _ at hmonotone
  linarith

end

end JSPPenrose.Jang
