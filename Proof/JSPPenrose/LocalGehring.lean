module

public import JSPPenrose.ReverseHolderTail
public import JSPPenrose.NestedTailMoments

/-! Local higher integrability from the ball reverse Holder inequality. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.StoppingScale

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem mass_threshold_identity (gap budget : ℝ) (hgap : 0 < gap) :
    ((4096 / volume.real (ball (0 : Point) 1)) * budget / gap ^ 3) *
        volume.real (ball (0 : Point) (gap / 16)) = budget := by
  have hunit : 0 < volume.real (ball (0 : Point) 1) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) (0 : Point) (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hvolume : volume.real (ball (0 : Point) (gap / 16)) =
      (gap / 16) ^ 3 * volume.real (ball (0 : Point) 1) := by
    simpa only [mul_one] using ball_volume_dilate (0 : Point) 1 (gap / 16) (by positivity)
  rw [hvolume]
  field_simp [hunit.ne', hgap.ne']
  <;> ring

theorem exists_local_higher_integrability_increment
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      ∀ (function : Point → ℝ), Continuous function →
        (∀ point, 0 ≤ function point) →
        ∀ (center : Point) (innerRadius outerRadius massBudget : ℝ),
          0 ≤ innerRadius → innerRadius < outerRadius → 0 < massBudget →
          (∫ point in ball center outerRadius, function point) ≤ massBudget →
          (∀ point radius, 0 < radius →
            ball point (4 * radius) ⊆ ball center outerRadius →
            (∫ other in ball point radius, function other ^ (5 / 3 : ℝ)) ≤
              coefficient * volume.real (ball point radius) *
                (⨍ other in ball point (4 * radius), function other) ^ (5 / 3 : ℝ)) →
          (∫ point in ball center innerRadius,
            function point ^ ((5 / 3 : ℝ) + increment)) ≤
            2 * (8 * ((4096 / volume.real (ball (0 : Point) 1)) * massBudget) /
                (outerRadius - innerRadius) ^ 3) ^ increment *
              (∫ point in ball center outerRadius, function point ^ (5 / 3 : ℝ)) := by
  obtain ⟨increment, hincrement, hincrementSmall, _, hmoment⟩ :=
    WeightedTailMoments.exists_uniform_nested_ball_moment_bound (16000 * coefficient)
      (by positivity)
  refine ⟨increment, hincrement, hincrementSmall, ?_⟩
  intro function hcontinuous hnonnegative center innerRadius outerRadius massBudget
    hinner hradii hmassBudget hmass hreverse
  have hunit : 0 < volume.real (ball (0 : Point) 1) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) (0 : Point) (by norm_num)).ne'
      measure_ball_lt_top.ne
  let cutoffCoefficient := (4096 / volume.real (ball (0 : Point) 1)) * massBudget
  have hcutoffCoefficient : 0 < cutoffCoefficient := by
    dsimp only [cutoffCoefficient]
    positivity
  let cutoff := fun first second : ℝ => cutoffCoefficient / (second - first) ^ 3
  have hcutoff (first second : ℝ) (hfirst : innerRadius ≤ first) (horder : first < second)
      (hsecond : second ≤ outerRadius) : 0 < cutoff first second := by
    dsimp only [cutoff]
    exact div_pos hcutoffCoefficient (pow_pos (sub_pos.mpr horder) 3)
  have hfinite (power : ℝ) (hpower : 0 ≤ power) :
      (∫⁻ point in ball center outerRadius, ENNReal.ofReal (function point ^ power)) ≠ ∞ := by
    have hpowerContinuous : Continuous (fun point => function point ^ power) :=
      hcontinuous.rpow_const (fun _ => Or.inr hpower)
    have hintegrable : IntegrableOn (fun point => function point ^ power)
        (ball center outerRadius) :=
      hpowerContinuous.continuousOn.integrableOn_of_subset_isCompact
        (isCompact_closedBall center _) isOpen_ball.measurableSet
        ball_subset_closedBall measure_ball_lt_top.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hintegrable
      (Eventually.of_forall fun _ => Real.rpow_nonneg (hnonnegative _) _)]
    exact ENNReal.ofReal_ne_top
  have hintegrable : IntegrableOn function (ball center outerRadius) :=
    hcontinuous.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall center _)
      isOpen_ball.measurableSet ball_subset_closedBall measure_ball_lt_top.ne
  have htail (first second : ℝ) (hfirst : innerRadius ≤ first) (horder : first < second)
      (hsecond : second ≤ outerRadius) (level : ℝ) (hlevel : cutoff first second < level) :
      (∫⁻ point in ball center first ∩ {point | level < function point},
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ))) ≤
        ENNReal.ofReal (16000 * coefficient) * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
          (∫⁻ point in ball center second ∩ {point | level / 2 < function point},
            ENNReal.ofReal (function point)) := by
    have hgap : 0 < second - first := sub_pos.mpr horder
    have hfirstNonnegative : 0 ≤ first := hinner.trans hfirst
    have hlevelPositive : 0 < level := (hcutoff first second hfirst horder hsecond).trans hlevel
    have hmassSecond : (∫ point in ball center second, function point) ≤
        level * volume.real (ball (0 : Point) ((second - first) / 16)) := by
      calc
        _ ≤ ∫ point in ball center outerRadius, function point :=
          integral_mono_measure (Measure.restrict_mono (ball_subset_ball hsecond) le_rfl)
            (Eventually.of_forall hnonnegative) hintegrable
        _ ≤ massBudget := hmass
        _ = cutoff first second * volume.real (ball (0 : Point) ((second - first) / 16)) := by
          exact (mass_threshold_identity (second - first) massBudget hgap).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hlevel.le ENNReal.toReal_nonneg
    exact nested_tail_of_reverse_holder function hcontinuous hnonnegative center first second
      coefficient level hfirstNonnegative horder hcoefficient hlevelPositive hmassSecond
      (fun point radius hradius hcontained =>
        hreverse point radius hradius (hcontained.trans (ball_subset_ball hsecond)))
  have hbound := hmoment volume function hcontinuous.measurable hnonnegative center
    innerRadius outerRadius cutoffCoefficient hinner hradii hcutoffCoefficient
    (hfinite (5 / 3) (by norm_num))
    (hfinite ((5 / 3 : ℝ) + increment) (by positivity)) cutoff hcutoff
    (fun _ _ _ _ _ => le_rfl) htail
  have hlowIdentity :
      (∫⁻ point in ball center outerRadius,
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ))).toReal =
      ∫ point in ball center outerRadius, function point ^ (5 / 3 : ℝ) := by
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => Real.rpow_nonneg (hnonnegative _) _)
      (hcontinuous.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable).symm
  have hhighIdentity :
      (∫⁻ point in ball center innerRadius,
        ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))).toReal =
      ∫ point in ball center innerRadius, function point ^ ((5 / 3 : ℝ) + increment) := by
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => Real.rpow_nonneg (hnonnegative _) _)
      (hcontinuous.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable).symm
  rw [hlowIdentity, hhighIdentity] at hbound
  exact hbound

end JSPPenrose.StoppingScale
