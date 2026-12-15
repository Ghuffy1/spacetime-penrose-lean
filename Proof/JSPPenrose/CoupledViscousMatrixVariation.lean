module

public import JSPPenrose.CoupledViscousAxialVariation
public import JSPPenrose.CoupledAxialMatrixVariation
public import JSPPenrose.CoupledProfileSlopeBound
public import JSPPenrose.CoupledProfileHeight
public import JSPPenrose.AxialSchurLipschitz
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Positivity

/-!
The viscosity-normalized profile coefficient and its actual Schur columns
vary uniformly along a matrix segment, independently of nonnegative viscosity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set Matrix
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

def profileMatrixViscousAxial (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value : ℝ) (covector : AxialSchur.Vector3) (viscosity : ℝ) : ℝ :=
  normSquareViscousAxialCoefficient (profileLapse scale)
    (profileHeight scale hscale (value, Real.sqrt (covector ⬝ᵥ (matrix *ᵥ covector))))
    (covector ⬝ᵥ (matrix *ᵥ covector)) viscosity

theorem modifiedMatrix_weighted_normalization (matrix : AxialSchur.Matrix3)
    (weight axial viscosity : ℝ) (hdenominator : weight + viscosity ≠ 0)
    (hentry : matrix 0 0 ≠ 0) :
    (weight + viscosity)⁻¹ • (weight • AxialSchur.modifiedMatrix matrix axial + viscosity • matrix) =
      AxialSchur.modifiedMatrix matrix ((weight * axial + viscosity) / (weight + viscosity)) := by
  ext row column
  simp only [AxialSchur.modifiedMatrix, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  field_simp [hdenominator, hentry]
  <;> ring

theorem modifiedMatrix_entry_bound (matrix : AxialSchur.Matrix3) (hmatrix : matrix.PosDef)
    (axial upper : ℝ) (haxial : 0 < axial) (haxialUpper : axial ≤ 1) (hupper : 0 ≤ upper)
    (hbound : ∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (matrix *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector))
    (row column : Fin 3) : |AxialSchur.modifiedMatrix matrix axial row column| ≤ upper := by
  let modified := AxialSchur.modifiedMatrix matrix axial
  have hmodified : modified.PosDef := AxialSchur.modifiedMatrix_posDef matrix hmatrix axial haxial haxialUpper
  have hdiagonal (index : Fin 3) : modified index index ≤ upper := by
    have horiginal : matrix index index ≤ upper := by
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hbound (Pi.single index 1)
    have hcoefficient : 0 ≤ (1 - axial) / matrix 0 0 :=
      div_nonneg (sub_nonneg.mpr haxialUpper) hmatrix.diag_pos.le
    have hcorrection : 0 ≤ ((1 - axial) / matrix 0 0) * (matrix index 0 * matrix index 0) :=
      mul_nonneg hcoefficient (mul_self_nonneg _)
    change matrix index index - ((1 - axial) / matrix 0 0) * (matrix index 0 * matrix index 0) ≤ upper
    linarith only [horiginal, hcorrection]
  have hcs : modified row column ^ 2 ≤ modified row row * modified column column := by
    simpa [pow_two, Matrix.mulVec_single_one, Matrix.col_apply] using
      hmodified.star_dotProduct_mulVec_mul_le (Pi.single row 1) (Pi.single column 1)
  have hproduct := mul_le_mul (hdiagonal row) (hdiagonal column) hmodified.diag_pos.le hupper
  have hsquare : |modified row column| ^ 2 ≤ upper ^ 2 := by
    rw [sq_abs,pow_two upper]
    exact hcs.trans hproduct
  exact (sq_le_sq₀ (abs_nonneg _) hupper).mp hsquare

private theorem quadratic_abs_le (matrix : AxialSchur.Matrix3) (vector : AxialSchur.Vector3) :
    |vector ⬝ᵥ (matrix *ᵥ vector)| ≤ 9 * ‖matrix‖ * (vector ⬝ᵥ vector) := by
  have hentry (index : Fin 3) : vector index ^ 2 ≤ vector ⬝ᵥ vector := by
    fin_cases index <;> simp [dotProduct, Fin.sum_univ_succ, pow_two] <;>
      nlinarith [sq_nonneg (vector 0), sq_nonneg (vector 1), sq_nonneg (vector 2)]
  have hproduct (row col : Fin 3) : |vector row * vector col| ≤ vector ⬝ᵥ vector := by
    have hsum := sq_nonneg (|vector row| - |vector col|)
    have hrow := hentry row
    have hcol := hentry col
    rw [abs_mul]
    nlinarith [sq_abs (vector row), sq_abs (vector col)]
  have hterm (row col : Fin 3) : |vector row * (matrix row col * vector col)| ≤
      ‖matrix‖ * (vector ⬝ᵥ vector) := by
    calc
      _ = |matrix row col| * |vector row * vector col| := by
        rw [abs_mul, abs_mul, abs_mul]
        ring
      _ ≤ ‖matrix‖ * (vector ⬝ᵥ vector) :=
        mul_le_mul (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm matrix)
          (hproduct row col) (abs_nonneg _) (norm_nonneg _)
  change |∑ row, vector row * ∑ col, matrix row col * vector col| ≤ _
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ row, |∑ col, vector row * (matrix row col * vector col)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ row, ∑ col, |vector row * (matrix row col * vector col)| :=
      Finset.sum_le_sum fun row _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _row : Fin 3, ∑ _col : Fin 3, ‖matrix‖ * (vector ⬝ᵥ vector) :=
      Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun col _ => hterm row col
    _ = _ := by simp [Fin.sum_univ_succ] <;> ring

theorem profileMatrixViscousAxial_zero (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value viscosity : ℝ) (hviscosity : 0 ≤ viscosity) :
    profileMatrixViscousAxial scale hscale matrix value 0 viscosity = 1 := by
  simp only [profileMatrixViscousAxial, Matrix.mulVec_zero, dotProduct_zero]
  exact normSquareViscousAxialCoefficient_zero_norm (profileLapse scale)
    (profileLapse_pos scale) _ viscosity hviscosity

theorem profileMatrixAxial_le_viscous (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value : ℝ) (covector : AxialSchur.Vector3)
    (viscosity : ℝ) (hnorm : 0 ≤ covector ⬝ᵥ (matrix *ᵥ covector)) (hviscosity : 0 ≤ viscosity) :
    profileMatrixAxial scale hscale matrix value covector ≤
      profileMatrixViscousAxial scale hscale matrix value covector viscosity :=
  (normSquareViscousAxialCoefficient_bounds (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) _ _ viscosity hnorm hviscosity).1

theorem exists_profileMatrixViscousAxial_uniform_bound (scale : ℝ) (hscale : 0 < scale)
    (lower : ℝ) (hlower : 0 < lower) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ viscosity : ℝ, 0 ≤ viscosity →
      ∀ first second : AxialSchur.Matrix3, ∀ value value' : ℝ,
      (∀ vector : AxialSchur.Vector3,
        lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (first *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3,
        lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (second *ᵥ vector)) →
      ∀ covector : AxialSchur.Vector3,
        |profileMatrixViscousAxial scale hscale second value' covector viscosity -
          profileMatrixViscousAxial scale hscale first value covector viscosity| ≤
            constant * (|value' - value| + 9 / lower * ‖second - first‖) := by
  obtain ⟨derivativeBound, hderivativeBound, hderivative⟩ := exists_profileSlope_derivative_bound scale
  have hslope : ∀ height, logarithmicSlope (profileLapse scale) height ≤ scale := by
    intro height
    rw [logarithmicSlope_profileLapse]
    exact (profileSlope_bounds hscale.le height).2
  have hslopeDerivative : ∀ height,
      |deriv (logarithmicSlope (profileLapse scale)) height| ≤ derivativeBound := by
    have hfunction : logarithmicSlope (profileLapse scale) = profileSlope scale :=
      funext (logarithmicSlope_profileLapse scale)
    rw [hfunction]
    exact hderivative
  obtain ⟨constant, hconstant, hvariation⟩ := exists_normSquareViscousAxial_derivative_bound
    (profileLapse scale) (profileLapse_contDiff scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) scale derivativeBound hscale.le hderivativeBound
    hslope hslopeDerivative
  refine ⟨constant, hconstant, ?_⟩
  intro viscosity hviscosity first second value value' hfirst hsecond covector
  by_cases hzero : covector = 0
  · subst covector
    rw [profileMatrixViscousAxial_zero scale hscale first value viscosity hviscosity,
      profileMatrixViscousAxial_zero scale hscale second value' viscosity hviscosity, sub_self, abs_zero]
    positivity
  let norm := covector ⬝ᵥ covector
  let firstNorm := covector ⬝ᵥ (first *ᵥ covector)
  let secondNorm := covector ⬝ᵥ (second *ᵥ covector)
  let normDerivative := secondNorm - firstNorm
  let valueDerivative := value' - value
  let square : ℝ → ℝ := fun time => firstNorm + time * normDerivative
  let values : ℝ → ℝ := fun time => value + time * valueDerivative
  let height : ℝ → ℝ := fun time => profileHeight scale hscale (values time, Real.sqrt (square time))
  let coefficient : ℝ → ℝ := fun time =>
    normSquareViscousAxialCoefficient (profileLapse scale) (height time) (square time) viscosity
  have hnorm : 0 < norm := by
    simpa only [norm, star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hzero
  have hfirstBound : lower * norm ≤ firstNorm := hfirst covector
  have hsecondBound : lower * norm ≤ secondNorm := hsecond covector
  have hsquare (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) : lower * norm ≤ square time := by
    have hfirstScaled := mul_le_mul_of_nonneg_left hfirstBound (sub_nonneg.mpr htime.2)
    have hsecondScaled := mul_le_mul_of_nonneg_left hsecondBound htime.1
    have htotal : (1 - time) * (lower * norm) + time * (lower * norm) = lower * norm := by ring
    have hsquareIdentity : square time = (1 - time) * firstNorm + time * secondNorm := by
      dsimp only [square, normDerivative]
      ring
    rw [hsquareIdentity]
    linarith only [hfirstScaled, hsecondScaled, htotal]
  have hsquarePositive (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) : 0 < square time :=
    (mul_pos hlower hnorm).trans_le (hsquare time htime)
  have hnormDerivative : |normDerivative| ≤ 9 * ‖second - first‖ * norm := by
    have h := quadratic_abs_le (second - first) covector
    simpa only [normDerivative, firstNorm, secondNorm, norm, Matrix.sub_mulVec, dotProduct_sub] using h
  have hratio (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      |normDerivative| / square time ≤ 9 / lower * ‖second - first‖ := by
    apply (div_le_iff₀ (hsquarePositive time htime)).mpr
    have hscaled := mul_le_mul_of_nonneg_left (hsquare time htime)
      (show 0 ≤ 9 / lower * ‖second - first‖ by positivity)
    have halgebra : (9 / lower * ‖second - first‖) * (lower * norm) =
        9 * ‖second - first‖ * norm := by field_simp [hlower.ne'] <;> ring
    rw [halgebra] at hscaled
    exact hnormDerivative.trans hscaled
  have hvalues (time : ℝ) : HasDerivAt values valueDerivative time := by
    simpa +instances only [values, id_eq, mul_one, mul_comm] using! ((hasDerivAt_id time).const_mul valueDerivative).const_add value
  have hsquares (time : ℝ) : HasDerivAt square normDerivative time := by
    have h := ((hasDerivAt_id time).const_mul normDerivative).const_add firstNorm
    simpa +instances only [square, id_eq, mul_one, mul_comm] using! h
  have hequation (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ other in 𝓝 time, heightResidual (profileLapse scale) (square other) (height other) = values other := by
    filter_upwards [(hsquares time).continuousAt (lt_mem_nhds (hsquarePositive time htime))] with other hother
    have h := profileHeight_equation scale hscale (values other, Real.sqrt (square other))
    have hsqrt : ‖Real.sqrt (square other)‖ ^ 2 = square other := by
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hother.le]
    simpa only [hsqrt] using h
  have hcoefficient (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      HasDerivAt coefficient (deriv coefficient time) time :=
    (hvariation viscosity hviscosity height values square time valueDerivative normDerivative
      (hvalues time) (hsquares time) (hsquarePositive time htime) (hequation time htime)).1.hasDerivAt
  have hbound (time : ℝ) (htime : time ∈ Ico (0 : ℝ) 1) :
      ‖deriv coefficient time‖ ≤ constant * (|valueDerivative| + 9 / lower * ‖second - first‖) := by
    have htime' := Ico_subset_Icc_self htime
    have h := (hvariation viscosity hviscosity height values square time valueDerivative normDerivative
      (hvalues time) (hsquares time) (hsquarePositive time htime') (hequation time htime')).2
    have hactual : ‖deriv coefficient time‖ ≤
        constant * (|valueDerivative| + |normDerivative| / square time) := by
      simpa only [Real.norm_eq_abs, coefficient] using h
    have hsum : |valueDerivative| + |normDerivative| / square time ≤
        |valueDerivative| + 9 / lower * ‖second - first‖ := by
      linarith only [hratio time htime']
    exact hactual.trans (mul_le_mul_of_nonneg_left hsum hconstant.le)
  have hestimate := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun time htime => (hcoefficient time htime).hasDerivWithinAt) hbound
  have hzeroValue : coefficient 0 = profileMatrixViscousAxial scale hscale first value covector viscosity := by
    simp [coefficient, height, values, square, firstNorm, profileMatrixViscousAxial]
  have honeValue : coefficient 1 = profileMatrixViscousAxial scale hscale second value' covector viscosity := by
    simp [coefficient, height, values, square, valueDerivative, normDerivative,
      firstNorm, secondNorm, profileMatrixViscousAxial]
  rw [hzeroValue, honeValue, Real.norm_eq_abs] at hestimate
  exact hestimate

theorem profileMatrixViscousAxial_bounds (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value : ℝ) (covector : AxialSchur.Vector3) (viscosity : ℝ)
    (hnorm : 0 ≤ covector ⬝ᵥ (matrix *ᵥ covector)) (hviscosity : 0 ≤ viscosity) :
    0 < profileMatrixViscousAxial scale hscale matrix value covector viscosity ∧
      profileMatrixViscousAxial scale hscale matrix value covector viscosity ≤ 1 := by
  let height := profileHeight scale hscale (value, Real.sqrt (covector ⬝ᵥ (matrix *ᵥ covector)))
  have hbounds := normSquareViscousAxialCoefficient_bounds (profileLapse scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le) height _ viscosity hnorm hviscosity
  have hdenominator : 0 < 1 + profileLapse scale height ^ 2 * (covector ⬝ᵥ (matrix *ᵥ covector)) := by positivity
  have hresponse := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height _ hnorm
  have hpositive : 0 < normSquareAxialCoefficient (profileLapse scale) height (covector ⬝ᵥ (matrix *ᵥ covector)) :=
    div_pos (by norm_num) (mul_pos hdenominator hresponse)
  exact ⟨hpositive.trans_le hbounds.1, hbounds.2⟩

theorem exists_profile_viscous_columns_uniform_bound (scale : ℝ) (hscale : 0 < scale)
    (lower upper : ℝ) (hlower : 0 < lower) (hupper : 0 ≤ upper) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ viscosity : ℝ, 0 ≤ viscosity →
      ∀ first second : AxialSchur.Matrix3, ∀ value value' : ℝ,
      first.IsHermitian → second.IsHermitian →
      (∀ vector : AxialSchur.Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (first *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (first *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (second *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (second *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      ∀ covector : AxialSchur.Vector3,
        max
          ‖WithLp.toLp 2 (AxialSchur.firstColumn (AxialSchur.modifiedMatrix first
              (profileMatrixViscousAxial scale hscale first value covector viscosity))) -
            WithLp.toLp 2 (AxialSchur.firstColumn (AxialSchur.modifiedMatrix second
              (profileMatrixViscousAxial scale hscale second value' covector viscosity)))‖
          ‖WithLp.toLp 2 (AxialSchur.secondColumn (AxialSchur.modifiedMatrix first
              (profileMatrixViscousAxial scale hscale first value covector viscosity))) -
            WithLp.toLp 2 (AxialSchur.secondColumn (AxialSchur.modifiedMatrix second
              (profileMatrixViscousAxial scale hscale second value' covector viscosity)))‖ ≤
          constant * (‖first - second‖ + |value - value'|) := by
  obtain ⟨axialConstant, haxialPositive, haxial⟩ :=
    exists_profileMatrixViscousAxial_uniform_bound scale hscale lower hlower
  obtain ⟨factorConstant, hfactor⟩ := AxialSchur.exists_columns_uniform_bound lower upper hlower hupper
  let constant : ℝ := ((factorConstant : ℝ) + 1) * (1 + axialConstant * (1 + 9 / lower))
  refine ⟨constant, by dsimp only [constant]; positivity, ?_⟩
  intro viscosity hviscosity first second value value' hfirst hsecond hfirstLower hfirstUpper hsecondLower hsecondUpper covector
  have hnorm : 0 ≤ covector ⬝ᵥ covector := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg covector
  have hfirstNorm := (mul_nonneg hlower.le hnorm).trans (hfirstLower covector)
  have hsecondNorm := (mul_nonneg hlower.le hnorm).trans (hsecondLower covector)
  have hfirstBounds := profileMatrixViscousAxial_bounds scale hscale first value covector viscosity hfirstNorm hviscosity
  have hsecondBounds := profileMatrixViscousAxial_bounds scale hscale second value' covector viscosity hsecondNorm hviscosity
  have hweights : |profileMatrixViscousAxial scale hscale first value covector viscosity -
      profileMatrixViscousAxial scale hscale second value' covector viscosity| ≤
        axialConstant * (|value - value'| + 9 / lower * ‖first - second‖) := by
    simpa only [abs_sub_comm, norm_sub_rev] using
      haxial viscosity hviscosity first second value value' hfirstLower hsecondLower covector
  have hcolumns := hfactor first second hfirst hsecond hfirstLower hfirstUpper hsecondLower hsecondUpper
    _ ⟨hfirstBounds.1.le, hfirstBounds.2⟩ _ ⟨hsecondBounds.1.le, hsecondBounds.2⟩
  apply hcolumns.trans
  have hfactorScale : (factorConstant : ℝ) ≤ (factorConstant : ℝ) + 1 := by linarith
  have hratio : 0 ≤ 9 / lower := by positivity
  have hargument : ‖first - second‖ + |profileMatrixViscousAxial scale hscale first value covector viscosity -
      profileMatrixViscousAxial scale hscale second value' covector viscosity| ≤
        (1 + axialConstant * (1 + 9 / lower)) * (‖first - second‖ + |value - value'|) := by
    have hextra := mul_nonneg (mul_nonneg haxialPositive.le hratio) (abs_nonneg (value - value'))
    have hmatrixExtra := mul_nonneg haxialPositive.le (norm_nonneg (first - second))
    nlinarith [hweights, abs_nonneg (value - value')]
  exact (mul_le_mul_of_nonneg_left hargument factorConstant.2).trans
    (by
      dsimp only [constant]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hfactorScale (by positivity))

end

end JSPPenrose.CoupledWarp
