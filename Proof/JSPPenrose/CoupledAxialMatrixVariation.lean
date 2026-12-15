module

public import JSPPenrose.CoupledAxialVariation
public import JSPPenrose.CoupledProfileSlopeBound
public import JSPPenrose.CoupledProfileHeight
public import JSPPenrose.AxialSchurLipschitz
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Positivity

/-!
The actual profile axial coefficient varies uniformly along a matrix
segment at a fixed covector. Its bound is independent of that covector.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set Matrix
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

def profileMatrixAxial (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value : ℝ) (covector : AxialSchur.Vector3) : ℝ :=
  normSquareAxialCoefficient (profileLapse scale)
    (profileHeight scale hscale (value, Real.sqrt (covector ⬝ᵥ (matrix *ᵥ covector))))
    (covector ⬝ᵥ (matrix *ᵥ covector))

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

theorem profileMatrixAxial_zero (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value : ℝ) :
    profileMatrixAxial scale hscale matrix value 0 = 1 := by
  simp [profileMatrixAxial, normSquareAxialCoefficient_zero]

theorem exists_profileMatrixAxial_uniform_bound (scale : ℝ) (hscale : 0 < scale)
    (lower : ℝ) (hlower : 0 < lower) :
    ∃ constant > 0, ∀ first second : AxialSchur.Matrix3, ∀ value value' : ℝ,
      (∀ vector : AxialSchur.Vector3,
        lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (first *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3,
        lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (second *ᵥ vector)) →
      ∀ covector : AxialSchur.Vector3,
        |profileMatrixAxial scale hscale second value' covector -
          profileMatrixAxial scale hscale first value covector| ≤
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
  obtain ⟨constant, hconstant, hvariation⟩ := exists_normSquareAxial_derivative_bound
    (profileLapse scale) (profileLapse_contDiff scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) scale derivativeBound hscale.le hderivativeBound
    hslope hslopeDerivative
  refine ⟨constant, hconstant, ?_⟩
  intro first second value value' hfirst hsecond covector
  by_cases hzero : covector = 0
  · subst covector
    rw [profileMatrixAxial_zero, profileMatrixAxial_zero, sub_self, abs_zero]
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
    normSquareAxialCoefficient (profileLapse scale) (height time) (square time)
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
      HasDerivAt coefficient (deriv coefficient time) time := by
    have h := hasDerivAt_normSquareAxialCoefficient (profileLapse scale)
      (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      height values square time valueDerivative normDerivative
      (hvalues time) (hsquares time) (hsquarePositive time htime) (hequation time htime)
    exact h.congr_deriv h.deriv.symm
  have hbound (time : ℝ) (htime : time ∈ Ico (0 : ℝ) 1) :
      ‖deriv coefficient time‖ ≤ constant * (|valueDerivative| + 9 / lower * ‖second - first‖) := by
    have htime' := Ico_subset_Icc_self htime
    have h := hvariation height values square time valueDerivative normDerivative
      (hvalues time) (hsquares time) (hsquarePositive time htime') (hequation time htime')
    have hactual : ‖deriv coefficient time‖ ≤
        constant * (|valueDerivative| + |normDerivative| / square time) := by
      simpa only [Real.norm_eq_abs, coefficient] using h
    have hsum : |valueDerivative| + |normDerivative| / square time ≤
        |valueDerivative| + 9 / lower * ‖second - first‖ := by
      linarith only [hratio time htime']
    exact hactual.trans (mul_le_mul_of_nonneg_left hsum hconstant.le)
  have hestimate := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun time htime => (hcoefficient time htime).hasDerivWithinAt) hbound
  have hzeroValue : coefficient 0 = profileMatrixAxial scale hscale first value covector := by
    simp [coefficient, height, values, square, firstNorm, profileMatrixAxial]
  have honeValue : coefficient 1 = profileMatrixAxial scale hscale second value' covector := by
    simp [coefficient, height, values, square, valueDerivative, normDerivative,
      firstNorm, secondNorm, profileMatrixAxial]
  rw [hzeroValue, honeValue, Real.norm_eq_abs] at hestimate
  exact hestimate

private theorem profileMatrixAxial_mem (scale : ℝ) (hscale : 0 < scale)
    (matrix : AxialSchur.Matrix3) (value : ℝ) (covector : AxialSchur.Vector3)
    (hnorm : 0 ≤ covector ⬝ᵥ (matrix *ᵥ covector)) :
    profileMatrixAxial scale hscale matrix value covector ∈ Icc (0 : ℝ) 1 := by
  let height := profileHeight scale hscale (value, Real.sqrt (covector ⬝ᵥ (matrix *ᵥ covector)))
  let denominator := 1 + profileLapse scale height ^ 2 * (covector ⬝ᵥ (matrix *ᵥ covector))
  let response := normSquareResponse (profileLapse scale) height (covector ⬝ᵥ (matrix *ᵥ covector))
  have hdenominator : 1 ≤ denominator := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hnorm)
  have hfraction : 0 ≤ 1 - denominator⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ (zero_lt_one.trans_le hdenominator)).mpr hdenominator)
  have hresponse : 4 ≤ response := by
    have hnonnegative := mul_nonneg
      (logarithmicSlope_nonneg (profileLapse scale) (profileLapse_pos scale)
        (profileLapse_monotone hscale.le) height) hfraction
    change 4 ≤ 4 + logarithmicSlope (profileLapse scale) height * (1 - denominator⁻¹)
    linarith
  have hpositive : 0 < denominator * response :=
    mul_pos (zero_lt_one.trans_le hdenominator) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hresponse)
  change 4 / (denominator * response) ∈ Icc (0 : ℝ) 1
  refine ⟨(div_pos (by norm_num) hpositive).le, (div_le_one hpositive).mpr ?_⟩
  nlinarith [hdenominator, hresponse]

theorem exists_profile_columns_uniform_bound (scale : ℝ) (hscale : 0 < scale)
    (lower upper : ℝ) (hlower : 0 < lower) (hupper : 0 ≤ upper) :
    ∃ constant > 0, ∀ first second : AxialSchur.Matrix3, ∀ value value' : ℝ,
      first.IsHermitian → second.IsHermitian →
      (∀ vector : AxialSchur.Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (first *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (first *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ (second *ᵥ vector)) →
      (∀ vector : AxialSchur.Vector3, vector ⬝ᵥ (second *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) →
      ∀ covector : AxialSchur.Vector3,
        max
          ‖WithLp.toLp 2 (AxialSchur.firstColumn (AxialSchur.modifiedMatrix first
              (profileMatrixAxial scale hscale first value covector))) -
            WithLp.toLp 2 (AxialSchur.firstColumn (AxialSchur.modifiedMatrix second
              (profileMatrixAxial scale hscale second value' covector)))‖
          ‖WithLp.toLp 2 (AxialSchur.secondColumn (AxialSchur.modifiedMatrix first
              (profileMatrixAxial scale hscale first value covector))) -
            WithLp.toLp 2 (AxialSchur.secondColumn (AxialSchur.modifiedMatrix second
              (profileMatrixAxial scale hscale second value' covector)))‖ ≤
          constant * (‖first - second‖ + |value - value'|) := by
  obtain ⟨axialConstant, haxialPositive, haxial⟩ :=
    exists_profileMatrixAxial_uniform_bound scale hscale lower hlower
  obtain ⟨factorConstant, hfactor⟩ := AxialSchur.exists_columns_uniform_bound lower upper hlower hupper
  let constant : ℝ := ((factorConstant : ℝ) + 1) * (1 + axialConstant * (1 + 9 / lower))
  refine ⟨constant, by dsimp only [constant]; positivity, ?_⟩
  intro first second value value' hfirst hsecond hfirstLower hfirstUpper hsecondLower hsecondUpper covector
  have hnorm : 0 ≤ covector ⬝ᵥ covector := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg covector
  have hfirstNorm := (mul_nonneg hlower.le hnorm).trans (hfirstLower covector)
  have hsecondNorm := (mul_nonneg hlower.le hnorm).trans (hsecondLower covector)
  have hfirstWeight := profileMatrixAxial_mem scale hscale first value covector hfirstNorm
  have hsecondWeight := profileMatrixAxial_mem scale hscale second value' covector hsecondNorm
  have hweights : |profileMatrixAxial scale hscale first value covector -
      profileMatrixAxial scale hscale second value' covector| ≤
        axialConstant * (|value - value'| + 9 / lower * ‖first - second‖) := by
    simpa only [abs_sub_comm, norm_sub_rev] using
      haxial first second value value' hfirstLower hsecondLower covector
  have hcolumns := hfactor first second hfirst hsecond hfirstLower hfirstUpper hsecondLower hsecondUpper
    _ hfirstWeight _ hsecondWeight
  apply hcolumns.trans
  have hfactorScale : (factorConstant : ℝ) ≤ (factorConstant : ℝ) + 1 := by linarith
  have hratio : 0 ≤ 9 / lower := by positivity
  have hargument : ‖first - second‖ + |profileMatrixAxial scale hscale first value covector -
      profileMatrixAxial scale hscale second value' covector| ≤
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
