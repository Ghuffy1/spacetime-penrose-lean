module

public import JSPPenrose.ProfileSourceSlopeBounds

/-! Uniform slope estimates for the actual tensor and prescribed-gradient source. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped NNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

theorem profileTensorSource_eq_normalized (scale : ℝ) (hscale : 0 < scale)
    (value : ℝ) (tensor : V →L[ℝ] V →L[ℝ] ℝ) (prescribedGradient slope : V) :
    profileTensorSource scale hscale (fun _ : Unit => value) (fun _ => tensor)
        (fun _ => prescribedGradient) () slope =
      let normalized := profileSpatialFlux scale hscale (fun _ : Unit => value) () slope
      let parameters := (profileSlope scale (profileHeight scale hscale (value, slope)),
        ‖normalized‖ ^ 2)
      MetricContraction.trace tensor - profileSourceCorrection parameters * tensor normalized normalized -
        profileSourceDrift parameters * inner ℝ prescribedGradient normalized := by
  let height := profileHeight scale hscale (value, slope)
  have hnorm := normalizedSlope_norm_sq_eq_fraction (profileLapse scale)
    (profileLapse_pos scale) height slope
  have hdenominator := (heightDenominator_pos (profileLapse scale) height slope).ne'
  have hresponse := (heightResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height slope).ne'
  have hcoefficient : profileSourceCorrection
      (profileSlope scale height, ‖normalizedSlope (profileLapse scale) height slope‖ ^ 2) =
      (logarithmicSlope (profileLapse scale) height + 4) /
        heightResponse (profileLapse scale) height slope := by
    simp only [profileSourceCorrection, hnorm, heightResponse, logarithmicSlope_profileLapse]
  have hdrift : profileSourceDrift
      (profileSlope scale height, ‖normalizedSlope (profileLapse scale) height slope‖ ^ 2) =
      logarithmicSlope (profileLapse scale) height *
        axialCoefficient (profileLapse scale) height slope := by
    rw [hnorm, profileSourceDrift, ← logarithmicSlope_profileLapse]
    dsimp only [heightFraction, heightResponse, axialCoefficient] at hresponse ⊢
    field_simp [hdenominator, hresponse]
    <;> ring
  change MetricContraction.trace tensor -
      ((logarithmicSlope (profileLapse scale) height + 4) /
        heightResponse (profileLapse scale) height slope) *
        tensor (normalizedSlope (profileLapse scale) height slope)
          (normalizedSlope (profileLapse scale) height slope) -
      fluxWeight (profileLapse scale) height slope *
        logarithmicSlope (profileLapse scale) height *
        axialCoefficient (profileLapse scale) height slope * inner ℝ prescribedGradient slope =
      MetricContraction.trace tensor - profileSourceCorrection
        (profileSlope scale height, ‖normalizedSlope (profileLapse scale) height slope‖ ^ 2) *
        tensor (normalizedSlope (profileLapse scale) height slope)
          (normalizedSlope (profileLapse scale) height slope) -
      profileSourceDrift
        (profileSlope scale height, ‖normalizedSlope (profileLapse scale) height slope‖ ^ 2) *
        inner ℝ prescribedGradient (normalizedSlope (profileLapse scale) height slope)
  rw [hcoefficient, hdrift]
  simp only [normalizedSlope, real_inner_smul_right]
  ring

theorem exists_profileTensorSource_slope_lipschitz (scale : ℝ) (hscale : 0 < scale)
    (tensorBound gradientBound : ℝ) (htensorBound : 0 ≤ tensorBound)
    (hgradientBound : 0 ≤ gradientBound) :
    ∃ constant : ℝ≥0, ∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [CompleteSpace W] [FiniteDimensional ℝ W], ∀ (tensor : W →L[ℝ] W →L[ℝ] ℝ),
      (∀ first second, |tensor first second| ≤ tensorBound * ‖first‖ * ‖second‖) →
      ∀ prescribedGradient : W, ‖prescribedGradient‖ ≤ gradientBound → ∀ value : ℝ,
        LipschitzWith constant (fun slope : W =>
          profileTensorSource scale hscale (fun _ : Unit => value) (fun _ => tensor)
            (fun _ => prescribedGradient) () slope) := by
  obtain ⟨correctionLip, driftLip, hcorrection, hdrift⟩ :=
    exists_profileSource_coefficient_lipschitz scale hscale.le
  obtain ⟨parameterLip, hparameter⟩ := exists_profileSource_parameter_lipschitz scale hscale
  let correctionBound := (scale + 4) / 4
  let constant : ℝ := (correctionLip : ℝ) * parameterLip * tensorBound +
    correctionBound * (2 * tensorBound * Real.exp 1) +
    (driftLip : ℝ) * parameterLip * gradientBound + scale * gradientBound * Real.exp 1
  have hconstant : 0 ≤ constant := by dsimp only [constant, correctionBound]; positivity
  refine ⟨⟨constant, hconstant⟩, ?_⟩
  intro W _ _ _ _ tensor htensor prescribedGradient hgradient value
  apply LipschitzWith.of_dist_le_mul
  intro first second
  let normalized := profileSpatialFlux (V := W) scale hscale (fun _ : Unit => value) ()
  let parameters := fun slope : W =>
    (profileSlope scale (profileHeight scale hscale (value, slope)), ‖normalized slope‖ ^ 2)
  have hmem (slope : W) : parameters slope ∈ Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1 :=
    profileSource_parameters_mem scale hscale value slope
  have hnorm (slope : W) : ‖normalized slope‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hnormalized : ‖normalized first - normalized second‖ ≤ Real.exp 1 * ‖first - second‖ :=
    (profileSpatialFlux_lipschitz (V := W) scale hscale (fun _ : Unit => value) ()).norm_sub_le first second
  have hparameters : ‖parameters first - parameters second‖ ≤ parameterLip * ‖first - second‖ :=
    (hparameter W value).norm_sub_le first second
  have hcorrectionDifference : |profileSourceCorrection (parameters first) -
      profileSourceCorrection (parameters second)| ≤
        (correctionLip : ℝ) * parameterLip * ‖first - second‖ := by
    have h := hcorrection.norm_sub_le (hmem first) (hmem second)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hparameters correctionLip.coe_nonneg).trans_eq (by ring))
  have hdriftDifference : |profileSourceDrift (parameters first) -
      profileSourceDrift (parameters second)| ≤
        (driftLip : ℝ) * parameterLip * ‖first - second‖ := by
    have h := hdrift.norm_sub_le (hmem first) (hmem second)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hparameters driftLip.coe_nonneg).trans_eq (by ring))
  have htensorValue (slope : W) : |tensor (normalized slope) (normalized slope)| ≤ tensorBound := by
    exact (htensor _ _).trans (by
      calc
        _ ≤ tensorBound * 1 * 1 := by gcongr <;> exact hnorm slope
        _ = _ := by ring)
  have htensorDifference : |tensor (normalized first) (normalized first) -
      tensor (normalized second) (normalized second)| ≤
        (2 * tensorBound * Real.exp 1) * ‖first - second‖ := by
    have hequal : tensor (normalized first) (normalized first) -
        tensor (normalized second) (normalized second) =
        tensor (normalized first - normalized second) (normalized first) +
          tensor (normalized second) (normalized first - normalized second) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      ring
    rw [hequal]
    apply (abs_add_le _ _).trans
    have hfirst := (htensor (normalized first - normalized second) (normalized first)).trans
      (mul_le_mul_of_nonneg_left (hnorm first)
        (mul_nonneg htensorBound (norm_nonneg _)))
    have hsecond := (htensor (normalized second) (normalized first - normalized second)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnorm second) htensorBound) (norm_nonneg _))
    have hsum := add_le_add hfirst hsecond
    nlinarith [mul_le_mul_of_nonneg_left hnormalized htensorBound]
  have hgradientValue (slope : W) : |inner ℝ prescribedGradient (normalized slope)| ≤ gradientBound :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hgradient (hnorm slope)
      (norm_nonneg _) hgradientBound).trans_eq (by ring))
  have hgradientDifference : |inner ℝ prescribedGradient (normalized first) -
      inner ℝ prescribedGradient (normalized second)| ≤ gradientBound * Real.exp 1 * ‖first - second‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hgradient hnormalized
      (norm_nonneg _) hgradientBound).trans_eq (by ring))
  have hcorrectionBound := profileSourceCorrection_bounds scale hscale.le (parameters second) (hmem second)
  have hdriftBound := profileSourceDrift_bounds scale hscale.le (parameters second) (hmem second)
  have hproductTensor : |profileSourceCorrection (parameters first) * tensor (normalized first) (normalized first) -
      profileSourceCorrection (parameters second) * tensor (normalized second) (normalized second)| ≤
        ((correctionLip : ℝ) * parameterLip * tensorBound +
          correctionBound * (2 * tensorBound * Real.exp 1)) * ‖first - second‖ := by
    have hequal : profileSourceCorrection (parameters first) * tensor (normalized first) (normalized first) -
        profileSourceCorrection (parameters second) * tensor (normalized second) (normalized second) =
        (profileSourceCorrection (parameters first) - profileSourceCorrection (parameters second)) *
          tensor (normalized first) (normalized first) + profileSourceCorrection (parameters second) *
            (tensor (normalized first) (normalized first) - tensor (normalized second) (normalized second)) := by ring
    rw [hequal]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hcorrectionBound.1]
    have hfirst := mul_le_mul hcorrectionDifference (htensorValue first) (abs_nonneg _) (by positivity)
    have hsecond := mul_le_mul hcorrectionBound.2 htensorDifference (abs_nonneg _)
      (by positivity)
    dsimp only [correctionBound] at *
    nlinarith only [hfirst, hsecond]
  have hproductGradient : |profileSourceDrift (parameters first) * inner ℝ prescribedGradient (normalized first) -
      profileSourceDrift (parameters second) * inner ℝ prescribedGradient (normalized second)| ≤
        ((driftLip : ℝ) * parameterLip * gradientBound + scale * gradientBound * Real.exp 1) *
          ‖first - second‖ := by
    have hequal : profileSourceDrift (parameters first) * inner ℝ prescribedGradient (normalized first) -
        profileSourceDrift (parameters second) * inner ℝ prescribedGradient (normalized second) =
        (profileSourceDrift (parameters first) - profileSourceDrift (parameters second)) *
          inner ℝ prescribedGradient (normalized first) + profileSourceDrift (parameters second) *
            (inner ℝ prescribedGradient (normalized first) - inner ℝ prescribedGradient (normalized second)) := by ring
    rw [hequal]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hdriftBound.1]
    have hfirst := mul_le_mul hdriftDifference (hgradientValue first) (abs_nonneg _) (by positivity)
    have hsecond := mul_le_mul hdriftBound.2 hgradientDifference (abs_nonneg _) hscale.le
    nlinarith only [hfirst, hsecond]
  simp only [dist_eq_norm]
  rw [Real.norm_eq_abs, profileTensorSource_eq_normalized,
    profileTensorSource_eq_normalized]
  change |(MetricContraction.trace tensor - _ - _) - (MetricContraction.trace tensor - _ - _)| ≤ _
  have hequal (firstTensor secondTensor firstGradient secondGradient : ℝ) :
      (MetricContraction.trace tensor - firstTensor - firstGradient) -
        (MetricContraction.trace tensor - secondTensor - secondGradient) =
        -(firstTensor - secondTensor) - (firstGradient - secondGradient) := by ring
  rw [hequal]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  change _ ≤ constant * ‖first - second‖
  exact (add_le_add hproductTensor hproductGradient).trans_eq (by dsimp only [constant]; ring)

theorem profileTensorSource_pair_bound (scale : ℝ) (hscale : 0 < scale)
    (value : ℝ) (tensor : V →L[ℝ] V →L[ℝ] ℝ) (prescribedGradient : V)
    (tensorBound gradientBound : ℝ) (htensorBound : 0 ≤ tensorBound)
    (htensor : ∀ first second, |tensor first second| ≤ tensorBound * ‖first‖ * ‖second‖)
    (hgradient : ‖prescribedGradient‖ ≤ gradientBound) (slope : V) :
    |profileTensorSource scale hscale (fun _ : Unit => value) (fun _ => tensor)
      (fun _ => prescribedGradient) () slope| ≤
      (Module.finrank ℝ V + 1) * tensorBound + scale * gradientBound := by
  let height := profileHeight scale hscale (value, slope)
  have hquadratic (vector : V) : |tensor vector vector| ≤ tensorBound * ‖vector‖ ^ 2 := by
    simpa only [pow_two, mul_assoc] using htensor vector vector
  have htrace := coupledTensorTrace_abs_le (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height slope tensor tensorBound htensorBound hquadratic
  have hlogarithmic : logarithmicSlope (profileLapse scale) height ≤ scale := by
    rw [logarithmicSlope_profileLapse]
    exact (profileSlope_bounds hscale.le height).2
  have hdrift := prescribedValueTerm_abs_le (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height slope prescribedGradient scale hlogarithmic
  exact (abs_sub _ _).trans (add_le_add htrace
    (hdrift.trans (mul_le_mul_of_nonneg_left hgradient hscale.le)))

end

end JSPPenrose.CoupledWarp
