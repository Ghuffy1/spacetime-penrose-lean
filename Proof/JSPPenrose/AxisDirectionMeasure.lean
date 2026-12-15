module

public import JSPPenrose.AxisDirectionPerturbation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Squared-integral and superlevel estimates for the actual axial direction. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open Filter MeasureTheory Set NormedSpace
open scoped ENNReal Topology

theorem axis_direction_square_integral_le
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (measure : Measure X) (reference : E) (derivative axis : X → E)
    (scale minimumSlope energy : ℝ) (hscale : 0 ≤ scale) (hminimum : 0 < minimumSlope)
    (hslope : minimumSlope ≤ ‖reference‖)
    (hmeasurable : Measurable (fun point => ‖axis point - normalize reference‖))
    (haxis : ∀ point, ‖axis point‖ ≤ 1)
    (hvector : ∀ point, ‖reference + scale • derivative point‖ • axis point =
      reference + scale • derivative point)
    (hderivative : Integrable (fun point => ‖derivative point‖ ^ 2) measure)
    (henergy : (∫ point, ‖derivative point‖ ^ 2 ∂measure) ≤ energy) :
    Integrable (fun point => ‖axis point - normalize reference‖ ^ 2) measure ∧
      (∫ point, ‖axis point - normalize reference‖ ^ 2 ∂measure) ≤
        (2 / minimumSlope) ^ 2 * scale ^ 2 * energy := by
  have hpoint (point : X) : ‖axis point - normalize reference‖ ^ 2 ≤
      ((2 / minimumSlope) ^ 2 * scale ^ 2) * ‖derivative point‖ ^ 2 := by
    have h := (axis_direction_affine_perturbation reference (derivative point) (axis point)
      scale minimumSlope hscale hminimum hslope (haxis point) (hvector point)).2
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    simpa only [mul_pow, mul_assoc] using hsquare
  have hboundIntegrable := hderivative.const_mul ((2 / minimumSlope) ^ 2 * scale ^ 2)
  have herrorIntegrable : Integrable (fun point => ‖axis point - normalize reference‖ ^ 2) measure :=
    hboundIntegrable.mono' (hmeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
      (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖axis point - normalize reference‖ : ℝ))] using hpoint point)
  refine ⟨herrorIntegrable, ?_⟩
  calc
    _ ≤ ∫ point, ((2 / minimumSlope) ^ 2 * scale ^ 2) * ‖derivative point‖ ^ 2 ∂measure :=
      integral_mono herrorIntegrable hboundIntegrable hpoint
    _ = ((2 / minimumSlope) ^ 2 * scale ^ 2) *
        (∫ point, ‖derivative point‖ ^ 2 ∂measure) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)

theorem real_measure_norm_superlevel_le_square_integral
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hnonnegative : ∀ point, 0 ≤ function point)
    (hintegrable : Integrable (fun point => function point ^ 2) measure)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    measure.real {point | threshold < function point} ≤
      (∫ point, function point ^ 2 ∂measure) / threshold ^ 2 := by
  have hsubset : {point | threshold < function point} ⊆
      {point | threshold ^ 2 ≤ function point ^ 2} := by
    intro point hpoint
    change threshold < function point at hpoint
    change threshold ^ 2 ≤ function point ^ 2
    nlinarith [hnonnegative point]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := measure) (Eventually.of_forall fun point => sq_nonneg (function point))
    hintegrable (threshold ^ 2)
  apply (le_div_iff₀ (sq_pos_of_pos hthreshold)).mpr
  calc
    _ ≤ measure.real {point | threshold ^ 2 ≤ function point ^ 2} * threshold ^ 2 :=
      mul_le_mul_of_nonneg_right (measureReal_mono hsubset) (sq_nonneg threshold)
    _ ≤ _ := by simpa only [mul_comm] using hmarkov

theorem axis_direction_superlevel_measure_le
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (measure : Measure X) [IsFiniteMeasure measure]
    (reference : E) (derivative axis : X → E)
    (scale minimumSlope energy threshold : ℝ)
    (hscale : 0 ≤ scale) (hminimum : 0 < minimumSlope)
    (hslope : minimumSlope ≤ ‖reference‖)
    (hmeasurable : Measurable (fun point => ‖axis point - normalize reference‖))
    (haxis : ∀ point, ‖axis point‖ ≤ 1)
    (hvector : ∀ point, ‖reference + scale • derivative point‖ • axis point =
      reference + scale • derivative point)
    (hderivative : Integrable (fun point => ‖derivative point‖ ^ 2) measure)
    (henergy : (∫ point, ‖derivative point‖ ^ 2 ∂measure) ≤ energy)
    (hthreshold : 0 < threshold) :
    measure.real {point | threshold < ‖axis point - normalize reference‖} ≤
      ((2 / minimumSlope) ^ 2 * scale ^ 2 * energy) / threshold ^ 2 := by
  obtain ⟨hintegrable, hbound⟩ := axis_direction_square_integral_le measure reference derivative axis
    scale minimumSlope energy hscale hminimum hslope hmeasurable haxis hvector hderivative henergy
  exact (real_measure_norm_superlevel_le_square_integral measure
    (fun point => ‖axis point - normalize reference‖) (fun _ => norm_nonneg _)
    hintegrable threshold hthreshold).trans
      (div_le_div_of_nonneg_right hbound (sq_nonneg threshold))

theorem axis_direction_superlevel_measures_tendsto_zero
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (measure : Measure X) [IsFiniteMeasure measure]
    (reference : ℕ → E) (derivative axis : ℕ → X → E)
    (scale : ℕ → ℝ) (minimumSlope energy threshold : ℝ)
    (hscale : ∀ index, 0 ≤ scale index) (hminimum : 0 < minimumSlope)
    (hslope : ∀ index, minimumSlope ≤ ‖reference index‖)
    (hmeasurable : ∀ index, Measurable (fun point => ‖axis index point - normalize (reference index)‖))
    (haxis : ∀ index point, ‖axis index point‖ ≤ 1)
    (hvector : ∀ index point,
      ‖reference index + scale index • derivative index point‖ • axis index point =
        reference index + scale index • derivative index point)
    (hderivative : ∀ index, Integrable (fun point => ‖derivative index point‖ ^ 2) measure)
    (henergy : ∀ index, (∫ point, ‖derivative index point‖ ^ 2 ∂measure) ≤ energy)
    (hthreshold : 0 < threshold) (hscaleLimit : Tendsto scale atTop (𝓝 0)) :
    Tendsto (fun index => measure.real
      {point | threshold < ‖axis index point - normalize (reference index)‖}) atTop (𝓝 0) := by
  have hupper : Tendsto (fun index =>
      ((2 / minimumSlope) ^ 2 * scale index ^ 2 * energy) / threshold ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_div] using
      (((hscaleLimit.pow 2).const_mul ((2 / minimumSlope) ^ 2)).mul_const energy).div_const (threshold ^ 2)
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun index => axis_direction_superlevel_measure_le measure (reference index) (derivative index)
      (axis index) (scale index) minimumSlope energy threshold (hscale index) hminimum
      (hslope index) (hmeasurable index) (haxis index) (hvector index) (hderivative index)
      (henergy index) hthreshold) hupper

end JSPPenrose
