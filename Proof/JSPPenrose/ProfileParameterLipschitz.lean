module

public import JSPPenrose.ProfileTensorSourceLipschitz
public import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform dependence of the actual profile on its prescribed value and prescribed gradient. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped ContDiff NNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem profileHeight_value_lipschitz (scale : ℝ) (hscale : 0 < scale) (slope : V) :
    LipschitzWith 1 (fun value => profileHeight scale hscale (value, slope)) := by
  have hderivative (value : ℝ) : HasDerivAt (fun other => profileHeight scale hscale (other, slope))
      (4 / heightResponse (profileLapse scale) (profileHeight scale hscale (value, slope)) slope) value := by
    have h := (profileHeight_hasFDerivAt scale hscale (value, slope)).comp_hasDerivAt value
      ((hasDerivAt_id value).prodMk (hasDerivAt_const value slope))
    simpa only [implicitHeightDerivative, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst, Prod.snd, innerSL_apply_apply, inner_zero_right, mul_zero, sub_zero,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, one_mul, zero_mul, smul_eq_mul, div_eq_mul_inv, mul_comm, Function.comp_def, id_eq] using h
  apply lipschitzWith_of_nnNorm_deriv_le (fun value => (hderivative value).differentiableAt)
  intro value
  rw [(hderivative value).deriv]
  have hresponse : 4 ≤ heightResponse (profileLapse scale)
      (profileHeight scale hscale (value, slope)) slope :=
    le_add_of_nonneg_right (mul_nonneg
      (logarithmicSlope_nonneg _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _)
      (heightFraction_nonneg _ _ _))
  have hnonnegative : 0 ≤ 4 / heightResponse (profileLapse scale)
      (profileHeight scale hscale (value, slope)) slope := div_nonneg (by norm_num) (by linarith)
  have hbound : 4 / heightResponse (profileLapse scale)
      (profileHeight scale hscale (value, slope)) slope ≤ 1 :=
    (div_le_one (by linarith)).mpr hresponse
  exact_mod_cast (show ‖4 / heightResponse (profileLapse scale)
    (profileHeight scale hscale (value, slope)) slope‖ ≤ (1 : ℝ) by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonnegative] using hbound)

theorem profileSpatialFlux_value_lipschitz (scale : ℝ) (hscale : 0 < scale) (slope : V) :
    LipschitzWith ⟨scale, hscale.le⟩ (fun value =>
      profileSpatialFlux scale hscale (fun _ : Unit => value) () slope) := by
  have hderivative (value : ℝ) := hasDerivAt_scalarFlux_value
    (profileLapse scale) (profileLapse_contDiff scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (profileHeight scale hscale) (profileHeight_equation scale hscale)
    value slope
  apply lipschitzWith_of_nnNorm_deriv_le (fun value => (hderivative value).differentiableAt)
  intro value
  change ‖deriv (fun other => scalarFlux (profileLapse scale) (profileHeight scale hscale)
    (other, slope)) value‖₊ ≤ _
  rw [(hderivative value).deriv]
  have hp := profileSlope_bounds hscale.le (profileHeight scale hscale (value, slope))
  have ha := axialCoefficient_le_one (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (profileHeight scale hscale (value, slope)) slope
  have ha0 := (axialCoefficient_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (profileHeight scale hscale (value, slope)) slope).le
  have hn := normalizedSlope_norm_le_one (profileLapse scale) (profileLapse_pos scale)
    (profileHeight scale hscale (value, slope)) slope
  have hcoefficient : 0 ≤ logarithmicSlope (profileLapse scale)
      (profileHeight scale hscale (value, slope)) *
        axialCoefficient (profileLapse scale) (profileHeight scale hscale (value, slope)) slope := by
    rw [logarithmicSlope_profileLapse]
    exact mul_nonneg hp.1 ha0
  have hbound : ‖(logarithmicSlope (profileLapse scale) (profileHeight scale hscale (value, slope)) *
      axialCoefficient (profileLapse scale) (profileHeight scale hscale (value, slope)) slope) •
        normalizedSlope (profileLapse scale) (profileHeight scale hscale (value, slope)) slope‖ ≤ scale := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoefficient, logarithmicSlope_profileLapse]
    calc
      _ ≤ (scale * 1) * 1 := mul_le_mul (mul_le_mul hp.2 ha ha0 hscale.le) hn
        (norm_nonneg _) (mul_nonneg hscale.le zero_le_one)
      _ = scale := by ring
  exact_mod_cast hbound

theorem exists_profileSource_parameter_value_lipschitz (scale : ℝ) (hscale : 0 < scale) :
    ∃ constant : ℝ≥0, ∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [CompleteSpace W], ∀ slope : W,
      LipschitzWith constant (fun value =>
        (profileSlope scale (profileHeight scale hscale (value, slope)),
          ‖profileSpatialFlux scale hscale (fun _ : Unit => value) () slope‖ ^ 2)) := by
  obtain ⟨bound, hbound, hprofileBound⟩ := exists_profileSlope_derivative_bound scale
  let profileLip : ℝ≥0 := ⟨bound, hbound⟩
  have hprofile : LipschitzWith profileLip (profileSlope scale) := by
    apply lipschitzWith_of_nnNorm_deriv_le ((profileSlope_contDiff scale).differentiable (by simp))
    intro value
    have hreal : ‖deriv (profileSlope scale) value‖ ≤ bound := by
      simpa only [Real.norm_eq_abs] using hprofileBound value
    exact_mod_cast hreal
  let constant := profileLip + ⟨2 * scale, by positivity⟩
  refine ⟨constant, ?_⟩
  intro W _ _ _ slope
  apply LipschitzWith.of_dist_le_mul
  intro first second
  let normalized := fun value => profileSpatialFlux scale hscale (fun _ : Unit => value) () slope
  have hfirstNorm : ‖normalized first‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hsecondNorm : ‖normalized second‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hnormDifference : |‖normalized first‖ - ‖normalized second‖| ≤ scale * |first - second| := by
    have h := (abs_norm_sub_norm_le (normalized first) (normalized second)).trans
      ((profileSpatialFlux_value_lipschitz scale hscale slope).norm_sub_le first second)
    simp only [Real.norm_eq_abs] at h
    convert! h using 1
  have hsquare : |‖normalized first‖ ^ 2 - ‖normalized second‖ ^ 2| ≤
      (2 * scale) * |first - second| := by
    have hequal : ‖normalized first‖ ^ 2 - ‖normalized second‖ ^ 2 =
        (‖normalized first‖ - ‖normalized second‖) * (‖normalized first‖ + ‖normalized second‖) := by ring
    rw [hequal, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum : ‖normalized first‖ + ‖normalized second‖ ≤ 2 := by linarith
    exact (mul_le_mul hnormDifference hsum (by positivity) (by positivity)).trans_eq (by ring)
  have hslope := (hprofile.comp (profileHeight_value_lipschitz scale hscale slope)).norm_sub_le first second
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  apply max_le
  · have hconstant : (profileLip : ℝ) ≤ (constant : ℝ) := by
      change (profileLip : ℝ) ≤ (profileLip : ℝ) + 2 * scale
      exact le_add_of_nonneg_right (by positivity)
    have hfirst : |profileSlope scale (profileHeight scale hscale (first, slope)) -
        profileSlope scale (profileHeight scale hscale (second, slope))| ≤
        (profileLip : ℝ) * |first - second| := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_one, mul_one] using hslope
    exact hfirst.trans
      (mul_le_mul_of_nonneg_right hconstant (abs_nonneg _))
  · have hconstant : 2 * scale ≤ (constant : ℝ) := by
      change 2 * scale ≤ (profileLip : ℝ) + 2 * scale
      exact le_add_of_nonneg_left profileLip.coe_nonneg
    exact hsquare.trans (mul_le_mul_of_nonneg_right hconstant (abs_nonneg _))

theorem exists_profileTensorSource_prescribed_lipschitz
    (scale : ℝ) (hscale : 0 < scale) (tensorBound gradientBound : ℝ)
    (htensorBound : 0 ≤ tensorBound) (hgradientBound : 0 ≤ gradientBound) :
    ∃ constant : ℝ≥0, ∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [CompleteSpace W] [FiniteDimensional ℝ W], ∀ tensor : W →L[ℝ] W →L[ℝ] ℝ,
      (∀ first second, |tensor first second| ≤ tensorBound * ‖first‖ * ‖second‖) →
      ∀ (firstValue secondValue : ℝ) (firstGradient secondGradient slope : W),
      ‖firstGradient‖ ≤ gradientBound → ‖secondGradient‖ ≤ gradientBound →
      |profileTensorSource scale hscale (fun _ : Unit => firstValue) (fun _ => tensor)
          (fun _ => firstGradient) () slope -
        profileTensorSource scale hscale (fun _ : Unit => secondValue) (fun _ => tensor)
          (fun _ => secondGradient) () slope| ≤
        constant * (|firstValue - secondValue| + ‖firstGradient - secondGradient‖) := by
  obtain ⟨parameterLip, hparameterLip⟩ := exists_profileSource_parameter_value_lipschitz scale hscale
  obtain ⟨correctionLip, driftLip, hcorrectionLip, hdriftLip⟩ :=
    exists_profileSource_coefficient_lipschitz scale hscale.le
  let coefficientBound := (scale + 4) / 4
  let valueConstant := (correctionLip : ℝ) * parameterLip * tensorBound +
    coefficientBound * (2 * tensorBound * scale) +
    (driftLip : ℝ) * parameterLip * gradientBound + scale * gradientBound * scale
  let constant := valueConstant + scale
  have hcoefficientBound : 0 ≤ coefficientBound := by dsimp only [coefficientBound]; positivity
  have hvalueConstant : 0 ≤ valueConstant := by dsimp only [valueConstant, coefficientBound]; positivity
  have hconstant : 0 ≤ constant := add_nonneg hvalueConstant hscale.le
  refine ⟨⟨constant, hconstant⟩, ?_⟩
  intro W _ _ _ _ tensor htensor firstValue secondValue firstGradient secondGradient slope hfirstGradient hsecondGradient
  let normalized := fun value => profileSpatialFlux scale hscale (fun _ : Unit => value) () slope
  let parameters := fun value => (profileSlope scale (profileHeight scale hscale (value, slope)),
    ‖normalized value‖ ^ 2)
  have hmem (value : ℝ) : parameters value ∈ Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1 :=
    profileSource_parameters_mem scale hscale value slope
  have hnorm (value : ℝ) : ‖normalized value‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hflux : ‖normalized firstValue - normalized secondValue‖ ≤ scale * |firstValue - secondValue| := by
    have h := (profileSpatialFlux_value_lipschitz scale hscale slope).norm_sub_le firstValue secondValue
    simp only [Real.norm_eq_abs] at h
    convert! h using 1
  have hparameters : ‖parameters firstValue - parameters secondValue‖ ≤
      parameterLip * |firstValue - secondValue| := by
    simpa only [Real.norm_eq_abs] using (hparameterLip W slope).norm_sub_le firstValue secondValue
  have hcorrection : |profileSourceCorrection (parameters firstValue) -
      profileSourceCorrection (parameters secondValue)| ≤
        (correctionLip : ℝ) * parameterLip * |firstValue - secondValue| := by
    have h := hcorrectionLip.dist_le_mul _ (hmem firstValue) _ (hmem secondValue)
    simp only [Real.dist_eq, dist_eq_norm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hparameters correctionLip.coe_nonneg).trans_eq (by ring))
  have hdrift : |profileSourceDrift (parameters firstValue) -
      profileSourceDrift (parameters secondValue)| ≤
        (driftLip : ℝ) * parameterLip * |firstValue - secondValue| := by
    have h := hdriftLip.dist_le_mul _ (hmem firstValue) _ (hmem secondValue)
    simp only [Real.dist_eq, dist_eq_norm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hparameters driftLip.coe_nonneg).trans_eq (by ring))
  have hcorrectionBound := profileSourceCorrection_bounds scale hscale.le _ (hmem secondValue)
  have hdriftBound := profileSourceDrift_bounds scale hscale.le _ (hmem secondValue)
  have htensorValue : |tensor (normalized firstValue) (normalized firstValue)| ≤ tensorBound := by
    exact (htensor _ _).trans (by
      calc
        _ ≤ tensorBound * 1 * 1 := by gcongr <;> exact hnorm firstValue
        _ = _ := by ring)
  have htensorDifference : |tensor (normalized firstValue) (normalized firstValue) -
      tensor (normalized secondValue) (normalized secondValue)| ≤
        (2 * tensorBound * scale) * |firstValue - secondValue| := by
    have hequal : tensor (normalized firstValue) (normalized firstValue) -
        tensor (normalized secondValue) (normalized secondValue) =
          tensor (normalized firstValue - normalized secondValue) (normalized firstValue) +
            tensor (normalized secondValue) (normalized firstValue - normalized secondValue) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      ring
    rw [hequal]
    apply (abs_add_le _ _).trans
    have hfirst := (htensor (normalized firstValue - normalized secondValue) (normalized firstValue)).trans
      (mul_le_mul_of_nonneg_left (hnorm firstValue) (mul_nonneg htensorBound (norm_nonneg _)))
    have hsecond := (htensor (normalized secondValue) (normalized firstValue - normalized secondValue)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnorm secondValue) htensorBound) (norm_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left hflux htensorBound]
  have hgradientValue : |inner ℝ firstGradient (normalized firstValue)| ≤ gradientBound :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hfirstGradient (hnorm firstValue)
      (norm_nonneg _) hgradientBound).trans_eq (by ring))
  have hgradientDifference : |inner ℝ firstGradient (normalized firstValue) -
      inner ℝ secondGradient (normalized secondValue)| ≤
        gradientBound * scale * |firstValue - secondValue| + ‖firstGradient - secondGradient‖ := by
    have hequal : inner ℝ firstGradient (normalized firstValue) -
        inner ℝ secondGradient (normalized secondValue) =
          inner ℝ firstGradient (normalized firstValue - normalized secondValue) +
            inner ℝ (firstGradient - secondGradient) (normalized secondValue) := by
      rw [inner_sub_right, inner_sub_left]
      ring
    rw [hequal]
    have hA := (abs_real_inner_le_norm firstGradient (normalized firstValue - normalized secondValue)).trans
      (mul_le_mul hfirstGradient hflux (norm_nonneg _) hgradientBound)
    have hB := (abs_real_inner_le_norm (firstGradient - secondGradient) (normalized secondValue)).trans
      (mul_le_mul_of_nonneg_left (hnorm secondValue) (norm_nonneg _))
    exact (abs_add_le _ _).trans (by nlinarith only [hA, hB])
  rw [profileTensorSource_eq_normalized, profileTensorSource_eq_normalized]
  change |(MetricContraction.trace tensor - _ - _) - (MetricContraction.trace tensor - _ - _)| ≤ _
  have halgebra (a b c d : ℝ) : (MetricContraction.trace tensor - a - b) -
      (MetricContraction.trace tensor - c - d) = -(a - c) - (b - d) := by ring
  rw [halgebra]
  have hproductTensor : |profileSourceCorrection (parameters firstValue) *
      tensor (normalized firstValue) (normalized firstValue) -
        profileSourceCorrection (parameters secondValue) * tensor (normalized secondValue) (normalized secondValue)| ≤
      ((correctionLip : ℝ) * parameterLip * tensorBound + coefficientBound * (2 * tensorBound * scale)) *
        |firstValue - secondValue| := by
    have hequal (a b c d : ℝ) : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    rw [hequal]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hcorrectionBound.1]
    have hA := mul_le_mul hcorrection htensorValue (abs_nonneg _) (by positivity)
    have hB := mul_le_mul hcorrectionBound.2 htensorDifference (abs_nonneg _) hcoefficientBound
    dsimp only [coefficientBound] at *
    nlinarith only [hA, hB]
  have hproductGradient : |profileSourceDrift (parameters firstValue) * inner ℝ firstGradient (normalized firstValue) -
      profileSourceDrift (parameters secondValue) * inner ℝ secondGradient (normalized secondValue)| ≤
      ((driftLip : ℝ) * parameterLip * gradientBound + scale * gradientBound * scale) *
        |firstValue - secondValue| + scale * ‖firstGradient - secondGradient‖ := by
    have hequal (a b c d : ℝ) : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    rw [hequal]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hdriftBound.1]
    have hA := mul_le_mul hdrift hgradientValue (abs_nonneg _) (by positivity)
    have hB := mul_le_mul hdriftBound.2 hgradientDifference (abs_nonneg _) hscale.le
    nlinarith only [hA, hB]
  have hsum : |-(profileSourceCorrection (parameters firstValue) *
      tensor (normalized firstValue) (normalized firstValue) -
        profileSourceCorrection (parameters secondValue) * tensor (normalized secondValue) (normalized secondValue)) -
      (profileSourceDrift (parameters firstValue) * inner ℝ firstGradient (normalized firstValue) -
        profileSourceDrift (parameters secondValue) * inner ℝ secondGradient (normalized secondValue))| ≤
        ((correctionLip : ℝ) * parameterLip * tensorBound + coefficientBound * (2 * tensorBound * scale)) *
          |firstValue - secondValue| +
        (((driftLip : ℝ) * parameterLip * gradientBound + scale * gradientBound * scale) *
          |firstValue - secondValue| + scale * ‖firstGradient - secondGradient‖) := by
    exact (abs_sub _ _).trans
      (add_le_add (by simpa only [abs_neg] using hproductTensor) hproductGradient)
  have hvalueCoefficient : valueConstant ≤ constant := le_add_of_nonneg_right hscale.le
  have hgradientCoefficient : scale ≤ constant := le_add_of_nonneg_left hvalueConstant
  change _ ≤ constant * (|firstValue - secondValue| + ‖firstGradient - secondGradient‖)
  dsimp only [valueConstant] at hvalueCoefficient
  have hA := mul_le_mul_of_nonneg_right hvalueCoefficient (abs_nonneg (firstValue - secondValue))
  have hB := mul_le_mul_of_nonneg_right hgradientCoefficient (norm_nonneg (firstGradient - secondGradient))
  nlinarith only [hsum, hA, hB]

end

end JSPPenrose.CoupledWarp
