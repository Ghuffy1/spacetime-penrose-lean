module

public import JSPPenrose.CoupledCoordinateFrame
public import JSPPenrose.CoupledViscousAxialVariation
public import JSPPenrose.MetricViscousFluxBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Spatial variation of the actual coordinate profile flux is controlled
through the implicit scalar height and the metric matrix itself.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

private def matrixOperatorMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
  (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap

private theorem matrixOperatorMap_apply (matrix : CovariantTensor) :
    matrixOperatorMap matrix = Elliptic.matrixCLM matrix := rfl

theorem exists_matrix_action_bound : ∃ bound : ℝ, 0 < bound ∧
    ∀ (matrix : CovariantTensor) (vector : SpatialPoint),
      ‖Elliptic.matrixCLM matrix vector‖ ≤ bound * ‖matrix‖ * ‖vector‖ := by
  refine ⟨‖matrixOperatorMap‖ + 1, by positivity, ?_⟩
  intro matrix vector
  have hmatrix : ‖Elliptic.matrixCLM matrix‖ ≤ (‖matrixOperatorMap‖ + 1) * ‖matrix‖ := by
    rw [← matrixOperatorMap_apply]
    exact (matrixOperatorMap.le_opNorm matrix).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hmatrix (norm_nonneg _))

private theorem profile_weight_logarithmic_derivative
    (scale : ℝ) (hscale : 0 < scale) (height value normSq : ℝ → ℝ)
    (point valueDerivative normDerivative : ℝ)
    (hvalue : HasDerivAt value valueDerivative point)
    (hnorm : HasDerivAt normSq normDerivative point) (hpositiveNorm : 0 < normSq point)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual (profileLapse scale) (normSq other) (height other) = value other) :
    ∃ rate : ℝ,
      HasDerivAt (fun other => normSquareFluxWeight (profileLapse scale) (height other) (normSq other))
        (normSquareFluxWeight (profileLapse scale) (height point) (normSq point) * rate) point ∧
      |rate| ≤ scale * |valueDerivative| + ((scale + 4) / 8) * (|normDerivative| / normSq point) := by
  let weight := normSquareFluxWeight (profileLapse scale) (height point) (normSq point)
  let slope := logarithmicSlope (profileLapse scale) (height point)
  let response := normSquareResponse (profileLapse scale) (height point) (normSq point)
  let axial := normSquareAxialCoefficient (profileLapse scale) (height point) (normSq point)
  let ratio := (slope + 4) / (2 * response)
  let rate := slope * axial * valueDerivative - ratio * weight ^ 2 * normDerivative
  have hnormNear : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other := by
    filter_upwards [hnorm.continuousAt (lt_mem_nhds hpositiveNorm)] with other hother
    exact hother.le
  have hweight := hasFDerivAt_fluxWeight_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    height value normSq hvalue.differentiableAt hnorm.differentiableAt hnormNear hequation
  refine ⟨rate, ?_, ?_⟩
  · apply hweight.hasDerivAt.congr_deriv
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      fderiv_apply_one_eq_deriv, hvalue.deriv, hnorm.deriv]
    change (slope * axial * weight) * valueDerivative -
      (ratio * weight ^ 3) * normDerivative = weight * rate
    dsimp only [rate]
    ring
  · have hslope : 0 ≤ slope :=
      logarithmicSlope_nonneg (profileLapse scale) (profileLapse_pos scale)
        (profileLapse_monotone hscale.le) (height point)
    have hslopeUpper : slope ≤ scale := by
      dsimp only [slope]
      rw [logarithmicSlope_profileLapse]
      exact (profileSlope_bounds hscale.le _).2
    let denominator := 1 + profileLapse scale (height point) ^ 2 * normSq point
    have hdenominator : 1 ≤ denominator := by exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hpositiveNorm.le)
    have hdenominatorPositive : 0 < denominator := zero_lt_one.trans_le hdenominator
    have hfraction : 0 ≤ 1 - denominator⁻¹ :=
      sub_nonneg.mpr ((inv_le_one₀ hdenominatorPositive).mpr hdenominator)
    have hresponse : 4 ≤ response := by
      have hproduct := mul_nonneg hslope hfraction
      change 4 ≤ 4 + slope * (1 - denominator⁻¹)
      linarith only [hproduct]
    have hresponsePositive : 0 < response := lt_of_lt_of_le (by norm_num) hresponse
    have haxial : 0 ≤ axial := by
      exact (div_pos (by norm_num) (mul_pos hdenominatorPositive hresponsePositive)).le
    have haxialUpper : axial ≤ 1 := by
      apply (div_le_one (mul_pos hdenominatorPositive hresponsePositive)).mpr
      exact hresponse.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdenominator hresponsePositive.le)
    have hratio : 0 ≤ ratio := by
      exact div_nonneg (by linarith only [hslope]) (mul_nonneg (by norm_num) hresponsePositive.le)
    have hratioUpper : ratio ≤ (scale + 4) / 8 := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * response) (by norm_num : (0 : ℝ) < 8)).mpr
      have hproduct := mul_le_mul_of_nonneg_left hresponse
        (show 0 ≤ 2 * (scale + 4) by positivity)
      nlinarith only [hproduct, hslopeUpper]
    have hweightSquare : weight ^ 2 * normSq point ≤ 1 := by
      have hsquare := Real.sq_sqrt hdenominatorPositive.le
      change (profileLapse scale (height point) / Real.sqrt denominator) ^ 2 * normSq point ≤ 1
      rw [div_pow, hsquare, div_mul_eq_mul_div]
      apply (div_le_iff₀ hdenominatorPositive).mpr
      dsimp only [denominator]
      nlinarith
    have hratioWeight : ratio * (weight ^ 2 * normSq point) ≤ (scale + 4) / 8 :=
      (mul_le_of_le_one_right hratio hweightSquare).trans hratioUpper
    have hslopeAxial : 0 ≤ slope * axial := mul_nonneg hslope haxial
    have hslopeAxialUpper : slope * axial ≤ scale :=
      (mul_le_of_le_one_right hslope haxialUpper).trans hslopeUpper
    have hfirst : |slope * axial * valueDerivative| ≤ scale * |valueDerivative| := by
      rw [abs_mul, abs_of_nonneg hslopeAxial]
      exact mul_le_mul_of_nonneg_right hslopeAxialUpper (abs_nonneg _)
    have hsecond : |ratio * weight ^ 2 * normDerivative| ≤
        ((scale + 4) / 8) * (|normDerivative| / normSq point) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hratio (sq_nonneg _))]
      calc
        _ = (ratio * (weight ^ 2 * normSq point)) * (|normDerivative| / normSq point) := by
          field_simp [hpositiveNorm.ne']
          <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratioWeight
          (div_nonneg (abs_nonneg _) hpositiveNorm.le)
    exact (abs_sub _ _).trans (add_le_add hfirst hsecond)

theorem exists_rawCoordinateFlux_spatial_bound (scale lower matrixBound viscosityBound : ℝ)
    (hscale : 0 < scale) (hlower : 0 < lower) (hmatrixBound : 0 ≤ matrixBound)
    (hviscosityBound : 0 ≤ viscosityBound) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ first second : CovariantTensor,
      ‖first‖ ≤ matrixBound → ‖second‖ ≤ matrixBound →
      (∀ vector : SpatialPoint, lower * ‖vector‖ ^ 2 ≤
        inner ℝ vector (Elliptic.matrixCLM first vector)) →
      (∀ vector : SpatialPoint, lower * ‖vector‖ ^ 2 ≤
        inner ℝ vector (Elliptic.matrixCLM second vector)) →
      ∀ value value' viscosity : ℝ, 0 ≤ viscosity → viscosity ≤ viscosityBound →
      ∀ covector : SpatialPoint,
        ‖(rawCoordinateFluxWeight scale hscale second value' covector + viscosity) •
            Elliptic.matrixCLM second covector -
          (rawCoordinateFluxWeight scale hscale first value covector + viscosity) •
            Elliptic.matrixCLM first covector‖ ≤
          constant * (‖second - first‖ + |value' - value|) * ‖covector‖ := by
  obtain ⟨matrixConstant, hmatrixConstant, hmatrixAction⟩ := exists_matrix_action_bound
  let rateConstant := scale + ((scale + 4) / 8) * (matrixConstant / lower)
  let constant := Real.exp 1 * rateConstant * matrixConstant * matrixBound +
    (Real.exp 1 + viscosityBound) * matrixConstant + 1
  have hrateConstant : 0 ≤ rateConstant := by dsimp [rateConstant]; positivity
  refine ⟨constant, by dsimp [constant]; positivity, ?_⟩
  intro first second hfirstNorm hsecondNorm hfirstLower hsecondLower value value' viscosity hviscosity hviscosityUpper covector
  by_cases hzero : covector = 0
  · subst covector
    simp only [map_zero, smul_zero, sub_self, norm_zero, mul_zero, le_refl]
  let firstNorm := inner ℝ covector (Elliptic.matrixCLM first covector)
  let secondNorm := inner ℝ covector (Elliptic.matrixCLM second covector)
  let normDerivative := secondNorm - firstNorm
  let valueDerivative := value' - value
  let square : ℝ → ℝ := fun time => firstNorm + time * normDerivative
  let values : ℝ → ℝ := fun time => value + time * valueDerivative
  let height : ℝ → ℝ := fun time => profileHeight scale hscale (values time, Real.sqrt (square time))
  let weight : ℝ → ℝ := fun time => normSquareFluxWeight (profileLapse scale) (height time) (square time)
  let image : ℝ → SpatialPoint := fun time => Elliptic.matrixCLM first covector +
    time • (Elliptic.matrixCLM (second - first) covector)
  let flux : ℝ → SpatialPoint := fun time => (weight time + viscosity) • image time
  let distance := ‖second - first‖ + |valueDerivative|
  have hnorm : 0 < ‖covector‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzero)
  have hfirst : lower * ‖covector‖ ^ 2 ≤ firstNorm := hfirstLower covector
  have hsecond : lower * ‖covector‖ ^ 2 ≤ secondNorm := hsecondLower covector
  have hsquare (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) : lower * ‖covector‖ ^ 2 ≤ square time := by
    have hfirstScaled := mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr htime.2)
    have hsecondScaled := mul_le_mul_of_nonneg_left hsecond htime.1
    have hid : square time = (1 - time) * firstNorm + time * secondNorm := by
      dsimp [square, normDerivative]
      ring
    rw [hid]
    nlinarith only [hfirstScaled, hsecondScaled]
  have hsquarePositive (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) : 0 < square time :=
    (mul_pos hlower hnorm).trans_le (hsquare time htime)
  have hmatrixDifference : Elliptic.matrixCLM (second - first) covector =
      Elliptic.matrixCLM second covector - Elliptic.matrixCLM first covector := by
    simp only [Elliptic.matrixCLM, map_sub, ContinuousLinearMap.sub_apply]
  have hnormDerivative : |normDerivative| ≤ matrixConstant * ‖second - first‖ * ‖covector‖ ^ 2 := by
    have hid : normDerivative = inner ℝ covector (Elliptic.matrixCLM (second - first) covector) := by
      simp only [hmatrixDifference, inner_sub_right, normDerivative, firstNorm, secondNorm]
    rw [hid]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hmatrixAction (second - first) covector) (norm_nonneg _)).trans_eq
        (by ring))
  have hratio (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      |normDerivative| / square time ≤ matrixConstant / lower * ‖second - first‖ := by
    apply (div_le_iff₀ (hsquarePositive time htime)).mpr
    have hscaled := mul_le_mul_of_nonneg_left (hsquare time htime)
      (show 0 ≤ matrixConstant / lower * ‖second - first‖ by positivity)
    have hid : (matrixConstant / lower * ‖second - first‖) * (lower * ‖covector‖ ^ 2) =
        matrixConstant * ‖second - first‖ * ‖covector‖ ^ 2 := by field_simp [hlower.ne'] <;> ring
    rw [hid] at hscaled
    exact hnormDerivative.trans hscaled
  have hvalues (time : ℝ) : HasDerivAt values valueDerivative time := by
    simpa +instances only [values, id_eq, mul_one, one_mul] using!
      ((hasDerivAt_id time).mul_const valueDerivative).const_add value
  have hsquares (time : ℝ) : HasDerivAt square normDerivative time := by
    simpa +instances only [square, id_eq, mul_one, one_mul] using!
      ((hasDerivAt_id time).mul_const normDerivative).const_add firstNorm
  have hequation (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ other in 𝓝 time, heightResidual (profileLapse scale) (square other) (height other) = values other := by
    filter_upwards [(hsquares time).continuousAt (lt_mem_nhds (hsquarePositive time htime))] with other hother
    have h := profileHeight_equation scale hscale (values other, Real.sqrt (square other))
    simpa only [height, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hother.le] using h
  have hweightDerivative (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ∃ rate : ℝ, HasDerivAt weight (weight time * rate) time ∧ |rate| ≤ rateConstant * distance := by
    obtain ⟨rate, hrate, hbound⟩ := profile_weight_logarithmic_derivative scale hscale height values square
      time valueDerivative normDerivative (hvalues time) (hsquares time) (hsquarePositive time htime) (hequation time htime)
    refine ⟨rate, hrate, hbound.trans ?_⟩
    have hratioBound := mul_le_mul_of_nonneg_left (hratio time htime)
      (show 0 ≤ (scale + 4) / 8 by positivity)
    dsimp only [rateConstant, distance]
    have hcrossFirst := mul_nonneg hscale.le (norm_nonneg (second - first))
    have hcrossSecond := mul_nonneg
      (show 0 ≤ ((scale + 4) / 8) * (matrixConstant / lower) by positivity) (abs_nonneg valueDerivative)
    nlinarith only [hratioBound, hcrossFirst, hcrossSecond]
  have himage (time : ℝ) : HasDerivAt image (Elliptic.matrixCLM (second - first) covector) time := by
    simpa +instances only [image, id_eq, one_smul] using!
      ((hasDerivAt_id time).smul_const (Elliptic.matrixCLM (second - first) covector)).const_add
        (Elliptic.matrixCLM first covector)
  have himageBound (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ‖image time‖ ≤ matrixConstant * matrixBound * ‖covector‖ := by
    have hid : image time = (1 - time) • Elliptic.matrixCLM first covector +
        time • Elliptic.matrixCLM second covector := by
      dsimp only [image]
      rw [hmatrixDifference, smul_sub, sub_smul, one_smul]
      module
    rw [hid]
    have hfirstBound := (hmatrixAction first covector).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfirstNorm hmatrixConstant.le) (norm_nonneg _))
    have hsecondBound := (hmatrixAction second covector).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsecondNorm hmatrixConstant.le) (norm_nonneg _))
    calc
      _ ≤ ‖(1 - time) • Elliptic.matrixCLM first covector‖ +
          ‖time • Elliptic.matrixCLM second covector‖ := norm_add_le _ _
      _ = (1 - time) * ‖Elliptic.matrixCLM first covector‖ +
          time * ‖Elliptic.matrixCLM second covector‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr htime.2), abs_of_nonneg htime.1]
      _ ≤ (1 - time) * (matrixConstant * matrixBound * ‖covector‖) +
          time * (matrixConstant * matrixBound * ‖covector‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hfirstBound (sub_nonneg.mpr htime.2))
          (mul_le_mul_of_nonneg_left hsecondBound htime.1)
      _ = _ := by ring
  have hweightBounds (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) : 0 < weight time ∧ weight time ≤ Real.exp 1 := by
    have hnormEq : ‖Real.sqrt (square time)‖ ^ 2 = square time := by
      rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hsquarePositive time htime).le]
    have hid : weight time = fluxWeight (profileLapse scale) (height time) (Real.sqrt (square time)) := by
      simp only [weight, fluxWeight, normSquareFluxWeight, heightDenominator, hnormEq]
    rw [hid]
    exact ⟨fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) _ _,
      (fluxWeight_le_lapse (profileLapse scale) (profileLapse_pos scale) _ _).trans (profileLapse_le_exp_one hscale _)⟩
  have hflux (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      ∃ rate : ℝ,
        HasDerivAt flux ((weight time * rate) • image time +
          (weight time + viscosity) • Elliptic.matrixCLM (second - first) covector) time ∧
        |rate| ≤ rateConstant * distance := by
    obtain ⟨rate, hrate, hrateBound⟩ := hweightDerivative time htime
    refine ⟨rate, ?_, hrateBound⟩
    rw [add_comm ((weight time * rate) • image time) ((weight time + viscosity) • Elliptic.matrixCLM (second - first) covector)]
    exact (hrate.add_const viscosity).smul (himage time)
  have hbound (time : ℝ) (htime : time ∈ Ico (0 : ℝ) 1) :
      ‖deriv flux time‖ ≤ constant * distance * ‖covector‖ := by
    have ht := Ico_subset_Icc_self htime
    obtain ⟨rate, hderivative, hr⟩ := hflux time ht
    rw [hderivative.deriv]
    have hw := hweightBounds time ht
    have hfirst : ‖(weight time * rate) • image time‖ ≤
        (Real.exp 1 * (rateConstant * distance)) * (matrixConstant * matrixBound * ‖covector‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hw.1]
      exact mul_le_mul (mul_le_mul hw.2 hr (abs_nonneg _) (Real.exp_pos 1).le)
        (himageBound time ht) (norm_nonneg _) (by positivity)
    have hsecond : ‖(weight time + viscosity) • Elliptic.matrixCLM (second - first) covector‖ ≤
        (Real.exp 1 + viscosityBound) * (matrixConstant * distance * ‖covector‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hw.1.le hviscosity)]
      apply mul_le_mul (add_le_add hw.2 hviscosityUpper) _ (norm_nonneg _) (by positivity)
      exact (hmatrixAction (second - first) covector).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg valueDerivative)) hmatrixConstant.le)
          (norm_nonneg _))
    apply ((norm_add_le _ _).trans (add_le_add hfirst hsecond)).trans
    dsimp only [constant]
    have hnonnegative : 0 ≤ distance * ‖covector‖ := by dsimp [distance]; positivity
    nlinarith only [hnonnegative]
  have hderivatives (time : ℝ) (htime : time ∈ Icc (0 : ℝ) 1) :
      HasDerivAt flux (deriv flux time) time := by
    obtain ⟨rate, hderivative, _⟩ := hflux time htime
    exact hderivative.congr_deriv hderivative.deriv.symm
  have hestimate := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun time htime => (hderivatives time htime).hasDerivWithinAt) hbound
  have hzeroFlux : flux 0 =
      (rawCoordinateFluxWeight scale hscale first value covector + viscosity) •
        Elliptic.matrixCLM first covector := by
    simp only [flux, weight, height, values, square, zero_mul, add_zero, image, zero_smul,
      firstNorm, rawCoordinateFluxWeight, rawCoordinateHeight]
  have honeFlux : flux 1 =
      (rawCoordinateFluxWeight scale hscale second value' covector + viscosity) •
        Elliptic.matrixCLM second covector := by
    simp only [flux, weight, height, values, square, one_mul, normDerivative, valueDerivative,
      add_sub_cancel, secondNorm, rawCoordinateFluxWeight, rawCoordinateHeight,
      image, hmatrixDifference, one_smul]
  rw [hzeroFlux, honeFlux] at hestimate
  exact hestimate

theorem positiveMatrix_viscous_flux_eq (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (viscosity : ℝ) (point covector : SpatialPoint) (hpositive : (matrix point).PosDef) :
    metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
      density prescribed viscosity point covector =
        density point • ((rawCoordinateFluxWeight scale hscale (matrix point) (prescribed point) covector + viscosity) •
          Elliptic.matrixCLM (matrix point) covector) := by
  rw [metricViscousProfileFlux_eq]
  have hflux := frame_raw_flux scale hscale (matrix point) hpositive (density point) (prescribed point) covector
  have hframe := positiveMatrixFrame_gram (matrix point) hpositive.posSemidef
  change metricProfileFlux scale hscale (fun _ : Unit => positiveMatrixFrame (matrix point))
      (fun _ => density point) (fun _ => prescribed point) () covector +
        viscosity • (density point • ((positiveMatrixFrame (matrix point)).adjoint
          (positiveMatrixFrame (matrix point) covector))) = _
  rw [hflux, ← ContinuousLinearMap.comp_apply, hframe]
  have hscaleSum : density point * rawCoordinateFluxWeight scale hscale (matrix point) (prescribed point) covector +
      viscosity * density point = density point *
        (rawCoordinateFluxWeight scale hscale (matrix point) (prescribed point) covector + viscosity) := by ring
  simp only [smul_smul, ← add_smul, hscaleSum]

theorem exists_metric_viscous_spatial_bound
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hmatrix : ContDiffOn ℝ 1 matrix region) (hdensity : ContDiffOn ℝ 1 density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    (lower : ℝ) (hlower : 0 < lower)
    (hcoercive : ∀ point ∈ region, ∀ vector : SpatialPoint,
      lower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale viscosityBound : ℝ) (hscale : 0 < scale) (hviscosityBound : 0 ≤ viscosityBound) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ viscosity : ℝ, 0 ≤ viscosity → viscosity ≤ viscosityBound →
      ∀ first ∈ region, ∀ second ∈ region, ∀ covector : SpatialPoint,
        ‖metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
            density prescribed viscosity first covector -
          metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
            density prescribed viscosity second covector‖ ≤
          constant * ‖first - second‖ * ‖covector‖ := by
  obtain ⟨rawMatrixBound, hrawMatrix⟩ := hcompact.exists_bound_of_continuousOn hmatrix.continuousOn
  obtain ⟨rawDensityBound, hrawDensity⟩ := hcompact.exists_bound_of_continuousOn hdensity.continuousOn
  let matrixBound := |rawMatrixBound| + 1
  let densityBound := |rawDensityBound| + 1
  have hmatrixBound : 0 ≤ matrixBound := by dsimp [matrixBound]; positivity
  have hdensityBound : 0 ≤ densityBound := by dsimp [densityBound]; positivity
  obtain ⟨matrixLip, hmatrixLip⟩ := hmatrix.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨densityLip, hdensityLip⟩ := hdensity.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨valueLip, hvalueLip⟩ := hprescribed.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨fluxConstant, hfluxConstant, hflux⟩ := exists_rawCoordinateFlux_spatial_bound
    scale lower matrixBound viscosityBound hscale hlower hmatrixBound hviscosityBound
  obtain ⟨matrixConstant, hmatrixConstant, hmatrixAction⟩ := exists_matrix_action_bound
  let constant := densityBound * fluxConstant * (matrixLip + valueLip) +
    densityLip * (Real.exp 1 + viscosityBound) * matrixConstant * matrixBound
  refine ⟨constant, by dsimp [constant]; positivity, ?_⟩
  intro viscosity hviscosity hnu first hfirst second hsecond covector
  have hmatrixAt (point : SpatialPoint) (hpoint : point ∈ region) : ‖matrix point‖ ≤ matrixBound :=
    (hrawMatrix point hpoint).trans ((le_abs_self rawMatrixBound).trans (le_add_of_nonneg_right zero_le_one))
  have hdensityAt : |density first| ≤ densityBound := by
    simpa only [Real.norm_eq_abs] using (hrawDensity first hfirst).trans
      ((le_abs_self rawDensityBound).trans (le_add_of_nonneg_right zero_le_one))
  have hmatrixDistance : ‖matrix first - matrix second‖ ≤ matrixLip * ‖first - second‖ := by
    simpa only [dist_eq_norm] using hmatrixLip.dist_le_mul first hfirst second hsecond
  have hvalueDistance : |prescribed first - prescribed second| ≤ valueLip * ‖first - second‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hvalueLip.dist_le_mul first hfirst second hsecond
  have hdensityDistance : |density first - density second| ≤ densityLip * ‖first - second‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hdensityLip.dist_le_mul first hfirst second hsecond
  let firstFlux := (rawCoordinateFluxWeight scale hscale (matrix first) (prescribed first) covector + viscosity) •
    Elliptic.matrixCLM (matrix first) covector
  let secondFlux := (rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) covector + viscosity) •
    Elliptic.matrixCLM (matrix second) covector
  have hfluxDistance : ‖firstFlux - secondFlux‖ ≤
      fluxConstant * (matrixLip + valueLip) * ‖first - second‖ * ‖covector‖ := by
    have h := hflux (matrix second) (matrix first) (hmatrixAt second hsecond) (hmatrixAt first hfirst)
      (hcoercive second hsecond) (hcoercive first hfirst) (prescribed second) (prescribed first)
      viscosity hviscosity hnu covector
    apply h.trans
    have hsum := add_le_add hmatrixDistance hvalueDistance
    calc
      _ ≤ fluxConstant * ((matrixLip + valueLip) * ‖first - second‖) * ‖covector‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hfluxConstant.le
        simpa only [add_mul] using hsum
      _ = _ := by ring
  have hweight : 0 < rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) covector ∧
      rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) covector ≤ Real.exp 1 := by
    unfold rawCoordinateFluxWeight
    rw [← frame_raw_height (matrix second) (hpositive second hsecond) scale hscale (prescribed second) covector]
    have hnorm := positiveMatrixFrame_norm_sq (matrix second) (hpositive second hsecond).posSemidef covector
    change 0 < normSquareFluxWeight _ _ _ ∧ _ ≤ _
    have hid : normSquareFluxWeight (profileLapse scale)
        (profileHeight scale hscale (prescribed second, positiveMatrixFrame (matrix second) covector))
        (inner ℝ covector (Elliptic.matrixCLM (matrix second) covector)) =
        fluxWeight (profileLapse scale)
          (profileHeight scale hscale (prescribed second, positiveMatrixFrame (matrix second) covector))
          (positiveMatrixFrame (matrix second) covector) := by
      simp only [fluxWeight, heightDenominator, normSquareFluxWeight, hnorm]
    rw [hid]
    exact ⟨fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) _ _,
      (fluxWeight_le_lapse (profileLapse scale) (profileLapse_pos scale) _ _).trans (profileLapse_le_exp_one hscale _)⟩
  have hfluxNorm : ‖secondFlux‖ ≤ (Real.exp 1 + viscosityBound) * matrixConstant * matrixBound * ‖covector‖ := by
    dsimp only [secondFlux]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hweight.1.le hviscosity)]
    have hmatrixNorm := (hmatrixAction (matrix second) covector).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmatrixAt second hsecond) hmatrixConstant.le)
        (norm_nonneg _))
    calc
      _ ≤ (Real.exp 1 + viscosityBound) * (matrixConstant * matrixBound * ‖covector‖) :=
        mul_le_mul (add_le_add hweight.2 hnu) hmatrixNorm (norm_nonneg _)
          (add_nonneg (Real.exp_pos 1).le hviscosityBound)
      _ = _ := by ring
  rw [positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed viscosity first covector (hpositive first hfirst),
    positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed viscosity second covector (hpositive second hsecond)]
  change ‖density first • firstFlux - density second • secondFlux‖ ≤ _
  have hsplit : density first • firstFlux - density second • secondFlux =
      density first • (firstFlux - secondFlux) + (density first - density second) • secondFlux := by module
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ densityBound * (fluxConstant * (matrixLip + valueLip) * ‖first - second‖ * ‖covector‖) +
        (densityLip * ‖first - second‖) *
          ((Real.exp 1 + viscosityBound) * matrixConstant * matrixBound * ‖covector‖) :=
      add_le_add (mul_le_mul hdensityAt hfluxDistance (norm_nonneg _) hdensityBound)
        (mul_le_mul hdensityDistance hfluxNorm (norm_nonneg _) (by positivity))
    _ = _ := by dsimp only [constant]; ring

end

end JSPPenrose.CoupledWarp
