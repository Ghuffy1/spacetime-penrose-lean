import JSPPenrose.CollarOffsetBounds

/-! A common early momentum estimate for shifted incoming coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open EmbeddedSurface
open scoped Interval
variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
set_option maxHeartbeats 600000

open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
theorem offset_early_bounds [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ) (terminal : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hincrease : ∀ point, 2 ≤ terminal - initial point)
    (haverage : ∀ point, 1 ≤ (terminal + initial point) / 2) :
    ∃ constant coefficient scaleThreshold : ℝ,
      0 < constant ∧ 0 < coefficient ∧ 0 < scaleThreshold ∧ ∀ u ∈ Icc (0:ℝ) 1,
      ∀ scale : ℝ, 0 < scale → scale < scaleThreshold →
      ∀ length : ℝ, 0 < length → length < 1 / 2 →
      ∀ height : ℝ, 0 ≤ height → height * length ≤ 1 → ∀ regularizer time : ℝ,
      time ∈ Icc (0 : ℝ) (1 / 2) → ∀ point : S,
        collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point ≤
          constant - coefficient * height / scale ∧
        |collarTangentialMomentumSize surface data field first second (offset initial u) terminal length scale time point| ≤
          constant / scale := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  obtain ⟨bound, hone, hb⟩ :=
    offset_momentum_bound surface data field first second initial terminal
      hfield hfirst hsecond hinitial hfirstPositive hsecondPositive
  obtain ⟨factorBound, hfactorBound, hfact⟩ :=
    offset_factor_bound surface data first second initial terminal
      hfirst hsecond hinitial hfirstPositive hsecondPositive
  let constant := Real.exp 1 * (bound ^ 3 + 4 * bound ^ 2 + 3 * bound + 1)
  let coefficient := 2 / bound
  have hbound : 0 < bound := lt_of_lt_of_le zero_lt_one hone
  have hexp : 0 < Real.exp (1 : ℝ) := Real.exp_pos _
  refine ⟨constant, coefficient, min 1 ((1 / 6) / factorBound), ?_, by positivity, by positivity, ?_⟩
  · dsimp only [constant]
    positivity
  intro u hu
  obtain ⟨hterminal,hcutoff,hdata,hlapse⟩ := hb u hu
  have hfactorEstimate := hfact u hu
  let a := offset initial u
  have ha := offset_smooth hinitial u
  have hinc (point : S) : 1 ≤ terminal - a point := by
    change 1 ≤ terminal - (initial point + u)
    linarith only [hincrease point,hu.2]
  have havg (point : S) : 1 ≤ (terminal + a point) / 2 := by
    change 1 ≤ (terminal + (initial point + u))/2
    linarith only [haverage point,hu.1]
  intro scale hscale hscaleSmall length hlength hlengthSmall height hheight hheightLength
    regularizer time htime point
  have hscaleOne : scale ≤ 1 := (hscaleSmall.trans_le (min_le_left _ _)).le
  have htimeOne : time ∈ Icc (0 : ℝ) 1 := ⟨htime.1, by linarith only [htime.2]⟩
  have hfactorSmall : |collarFactor first second a terminal length scale (point, time)| ≤ 1 / 6 := by
    have hfactor := (hfactorEstimate length hlength hlengthSmall scale hscale.le time htimeOne point).1
    have hproduct : scale * factorBound < 1 / 6 :=
      (lt_div_iff₀ hfactorBound).mp (hscaleSmall.trans_le (min_le_right _ _))
    exact hfactor.trans hproduct.le
  have hfactorExp : Real.exp (-2 * collarFactor first second a terminal length scale (point, time)) ≤
      Real.exp 1 := Real.exp_le_exp.mpr (by
        have h := (abs_le.mp hfactorSmall).1
        linarith only [h])
  have hfactorHalfExp : Real.exp (-collarFactor first second a terminal length scale (point, time)) ≤
      Real.exp 1 := Real.exp_le_exp.mpr (by
        have h := (abs_le.mp hfactorSmall).1
        linarith only [h])
  let parameter := CollarConstraint.driftCutoff time
  let lapseValue := logLapseInterpolation first second parameter point
  have hparameter : parameter ∈ Icc (0 : ℝ) 1 := CollarConstraint.driftCutoff_range time
  have hlapseValue : 0 < lapseValue := logLapseInterpolation_positive first second _ _
  have hlower : scale / bound ≤ collarLapse first second scale (point, time) := by
    change scale / bound ≤ scale * lapseValue
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (hlapse parameter hparameter point).1 hscale.le
  have hupper : collarLapse first second scale (point, time) ≤ scale * bound := by
    exact mul_le_mul_of_nonneg_left (hlapse parameter hparameter point).2 hscale.le
  have hlapsePositive := collarLapse_positive first second scale hscale (point, time)
  have hpoint := hdata point
  have hfieldNorm : ‖field point‖ ≤ bound := by
    simpa only [surfaceFieldSize_eq_norm] using hpoint.2.2.1
  have hinitialGradient : ‖surface.surfaceGradient data a point‖ ≤ bound := by
    simpa only [surfaceFieldSize_eq_norm] using hpoint.2.2.2.1
  have hlogFirst : ‖surface.surfaceLogarithmicGradient data first point‖ ≤ bound := by
    simpa only [surfaceFieldSize_eq_norm] using hpoint.2.2.2.2.1
  have hlogSecond : ‖surface.surfaceLogarithmicGradient data second point‖ ≤ bound := by
    simpa only [surfaceFieldSize_eq_norm] using hpoint.2.2.2.2.2
  have hlogNorm : ‖surface.surfaceLogarithmicGradient data
      (logLapseInterpolation first second parameter) point‖ ≤ bound := by
    rw [surface.logarithmicGradient_logLapseInterpolation data hfirst hsecond hfirstPositive hsecondPositive]
    calc
      _ ≤ ‖parameter • surface.surfaceLogarithmicGradient data first point‖ +
        ‖(1 - parameter) • surface.surfaceLogarithmicGradient data second point‖ := norm_add_le _ _
      _ = parameter * ‖surface.surfaceLogarithmicGradient data first point‖ +
        (1 - parameter) * ‖surface.surfaceLogarithmicGradient data second point‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hparameter.1,
            Real.norm_of_nonneg (sub_nonneg.mpr hparameter.2)]
      _ ≤ parameter * bound + (1 - parameter) * bound :=
        add_le_add (mul_le_mul_of_nonneg_left hlogFirst hparameter.1)
          (mul_le_mul_of_nonneg_left hlogSecond (sub_nonneg.mpr hparameter.2))
      _ = bound := by ring
  have hscaledField : ‖parameter • field point‖ ≤ bound := by
    rw [norm_smul, Real.norm_of_nonneg hparameter.1]
    exact (mul_le_mul_of_nonneg_left hfieldNorm hparameter.1).trans
      (by nlinarith only [hparameter.2, hbound])
  have hpairing : |surface.inducedMetric data point (parameter • field point)
      (surface.surfaceLogarithmicGradient data (logLapseInterpolation first second parameter) point)| ≤ bound ^ 2 := by
    change |inner ℝ (parameter • field point)
      (surface.surfaceLogarithmicGradient data (logLapseInterpolation first second parameter) point)| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hscaledField hlogNorm (norm_nonneg _) hbound.le).trans_eq (sq _).symm)
  have hremainder : |collarNormalRemainder surface data field first second time point| ≤
      bound + 2 * bound ^ 2 := by
    unfold collarNormalRemainder
    calc
      _ ≤ |parameter * surface.surfaceDivergence data field point| +
        |2 * surface.inducedMetric data point (parameter • field point)
          (surface.surfaceLogarithmicGradient data (logLapseInterpolation first second parameter) point)| :=
        abs_add_le _ _
      _ ≤ bound + 2 * bound ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hparameter.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add
          ((mul_le_mul_of_nonneg_left hpoint.2.1 hparameter.1).trans
            (by nlinarith only [hparameter.2, hbound]))
          (mul_le_mul_of_nonneg_left hpairing (by norm_num))
  have hforce := CollarConstraint.fullCoefficient_first_interval_lower_bound
    (a point) terminal height length regularizer time hheight hlength hheightLength
    (hinc point) (havg point) htime.2
  have hnegative : coefficient * height / scale ≤
      2 * (deriv (CollarConstraint.fullCoefficient (a point) terminal length) time +
        CollarConstraint.fullCorrection terminal height length regularizer time *
          collarCoefficient a terminal length (point, time)) /
        collarLapse first second scale (point, time) := by
    have hforceNonnegative : 0 ≤ 2 *
        (deriv (CollarConstraint.fullCoefficient (a point) terminal length) time +
          CollarConstraint.fullCorrection terminal height length regularizer time *
            CollarConstraint.fullCoefficient (a point) terminal length time) :=
      mul_nonneg (by norm_num) (hheight.trans hforce)
    have h := div_le_div₀ hforceNonnegative
      (mul_le_mul_of_nonneg_left hforce (by norm_num)) hlapsePositive hupper
    have hidentity : coefficient * height / scale = 2 * height / (scale * bound) := by
      dsimp only [coefficient]
      field_simp [hscale.ne', hbound.ne']
    rw [hidentity]
    exact h
  have hcoefficientAbs : |collarCoefficient a terminal length (point, time)| ≤ bound := by
    have hvalueRange := CollarConstraint.initialCoefficient_range (a point) terminal length time
      hlength htime.1 (by linarith only [hinc point])
    have hvalue : collarCoefficient a terminal length (point, time) =
        CollarConstraint.initialCoefficient (a point) terminal length time :=
      (CollarConstraint.fullCoefficient_initial_germ (a point) terminal length time
        (by linarith only [htime.2])).eq_of_nhds
    rw [hvalue]
    apply abs_le.mpr
    exact ⟨(abs_le.mp hpoint.1).1.trans hvalueRange.1,
      hvalueRange.2.trans ((le_abs_self terminal).trans hterminal)⟩
  have hcoefficientGradient : ‖surface.surfaceGradient data
      (fun other => collarCoefficient a terminal length (other, time)) point‖ ≤ bound := by
    rw [surface.collarCoefficient_spatial_gradient data a terminal length time ha point,
      CollarConstraint.terminalCoefficient_eq_height 1 time (by linarith only [htime.2]), one_mul,
      norm_smul, Real.norm_of_nonneg
        (sub_nonneg.mpr (CollarConstraint.initialCoefficientCutoff_range length time hlength htime.1).2)]
    have hchi := CollarConstraint.initialCoefficientCutoff_range length time hlength htime.1
    exact (mul_le_mul_of_nonneg_left hinitialGradient (sub_nonneg.mpr hchi.2)).trans
      (by nlinarith only [hchi.1, hbound])
  have hderivativeRatio : |deriv CollarConstraint.driftCutoff time /
      collarLapse first second scale (point, time)| ≤ bound ^ 2 / scale := by
    rw [abs_div, abs_of_pos hlapsePositive]
    have h := div_le_div₀ hbound.le (hcutoff time htimeOne) (div_pos hscale hbound) hlower
    have hidentity : bound / (scale / bound) = bound ^ 2 / scale := by
      field_simp [hscale.ne', hbound.ne']
    rwa [hidentity] at h
  have hvector : ‖collarTangentialMomentumVector surface data field first second a terminal length scale time point‖ ≤
      (bound ^ 3 + 2 * bound ^ 2 + 2 * bound) / scale := by
    have hfirstTerm : ‖(deriv CollarConstraint.driftCutoff time /
        collarLapse first second scale (point, time)) • field point‖ ≤
        (bound ^ 2 / scale) * bound := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hderivativeRatio hfieldNorm (norm_nonneg _) (div_nonneg (sq_nonneg _) hscale.le)
    have hsecondTerm : ‖(2 * collarCoefficient a terminal length (point, time)) •
        (parameter • field point)‖ ≤ (2 * bound) * bound := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcoefficientAbs (by norm_num)) hscaledField
        (norm_nonneg _) (by positivity)
    have hthirdTerm : ‖(2 : ℝ) • surface.surfaceGradient data
        (fun other => collarCoefficient a terminal length (other, time)) point‖ ≤ 2 * bound := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hcoefficientGradient (by norm_num)
    unfold collarTangentialMomentumVector
    calc
      _ ≤ ‖(deriv CollarConstraint.driftCutoff time / collarLapse first second scale (point, time)) • field point‖ +
        ‖(2 * collarCoefficient a terminal length (point, time)) • (parameter • field point)‖ +
        ‖(2 : ℝ) • surface.surfaceGradient data
          (fun other => collarCoefficient a terminal length (other, time)) point‖ := by
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (bound ^ 2 / scale) * bound + (2 * bound) * bound + 2 * bound := by
        exact add_le_add (add_le_add hfirstTerm hsecondTerm) hthirdTerm
      _ ≤ (bound ^ 3 + 2 * bound ^ 2 + 2 * bound) / scale := by
        apply (le_div_iff₀ hscale).mpr
        have hnonnegative : 0 ≤ 2 * bound ^ 2 + 2 * bound := by positivity
        have hsmall := mul_le_mul_of_nonneg_left hscaleOne hnonnegative
        calc
          _ = bound ^ 3 + (2 * bound ^ 2 + 2 * bound) * scale := by
            field_simp [hscale.ne']
            ring
          _ ≤ _ := by nlinarith only [hsmall]
  constructor
  · have hmain : Real.exp (-2 * collarFactor first second a terminal length scale (point, time)) *
        collarNormalRemainder surface data field first second time point ≤ constant := by
      calc
        _ ≤ Real.exp (-2 * collarFactor first second a terminal length scale (point, time)) *
            |collarNormalRemainder surface data field first second time point| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
        _ ≤ Real.exp 1 * (bound + 2 * bound ^ 2) :=
          mul_le_mul hfactorExp hremainder (abs_nonneg _) hexp.le
        _ ≤ constant := by
          dsimp only [constant]
          apply mul_le_mul_of_nonneg_left _ hexp.le
          nlinarith only [hbound, sq_nonneg bound, pow_nonneg hbound.le 3]
    change _ - _ ≤ _
    linarith only [hmain, hnegative]
  · change |Real.exp (-collarFactor first second a terminal length scale (point, time)) *
      surfaceFieldSize surface data
        (collarTangentialMomentumVector surface data field first second a terminal length scale time) point| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _), surfaceFieldSize_eq_norm, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ Real.exp 1 * ((bound ^ 3 + 2 * bound ^ 2 + 2 * bound) / scale) :=
        mul_le_mul hfactorHalfExp hvector (norm_nonneg _) hexp.le
      _ ≤ constant / scale := by
        apply (le_div_iff₀ hscale).mpr
        calc
          _ = Real.exp 1 * (bound ^ 3 + 2 * bound ^ 2 + 2 * bound) := by
            field_simp [hscale.ne']
          _ ≤ constant := by
            dsimp only [constant]
            apply mul_le_mul_of_nonneg_left _ hexp.le
            nlinarith only [sq_nonneg bound, hbound]

end JSPPenrose.FixedProfileJet.ExhaustionData
