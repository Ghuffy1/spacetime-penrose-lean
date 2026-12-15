module

public import JSPPenrose.StoppingScale
public import JSPPenrose.StoppingBallTail
public import JSPPenrose.AffineBallIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integral estimates for the enlarged stopping balls. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.StoppingScale

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem ball_volume_dilate (center : Point) (radius factor : ℝ) (hfactor : 0 ≤ factor) :
    volume.real (ball center (factor * radius)) =
      factor ^ 3 * volume.real (ball center radius) := by
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_mul hfactor, mul_pow, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hfactor]
  ring

theorem average_le_of_containing_ball
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (center : Point) (smallRadius largeRadius factor level : ℝ)
    (hsmallRadius : 0 < smallRadius) (hradii : smallRadius ≤ largeRadius)
    (hfactor : 0 ≤ factor)
    (hvolume : volume.real (ball center largeRadius) ≤
      factor * volume.real (ball center smallRadius))
    (haverage : (⨍ point in ball center largeRadius, function point) ≤ level) :
    (⨍ point in ball center smallRadius, function point) ≤ factor * level := by
  have hlargeRadius : 0 < largeRadius := hsmallRadius.trans_le hradii
  have hlargeIntegral : IntegrableOn function (ball center largeRadius) :=
    hcontinuous.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall center _)
      isOpen_ball.measurableSet ball_subset_closedBall measure_ball_lt_top.ne
  have hsmallVolume : 0 < volume.real (ball center smallRadius) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) center hsmallRadius).ne' measure_ball_lt_top.ne
  have hlargeVolume : 0 < volume.real (ball center largeRadius) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) center hlargeRadius).ne' measure_ball_lt_top.ne
  have hnonnegativeAverage : 0 ≤ (⨍ point in ball center largeRadius, function point) :=
    average_nonneg_of_ae (Eventually.of_forall hnonnegative)
  have hlevel : 0 ≤ level := hnonnegativeAverage.trans haverage
  have hlargeBound : (∫ point in ball center largeRadius, function point) ≤
      volume.real (ball center largeRadius) * level := by
    rw [setAverage_eq] at haverage
    have h := mul_le_mul_of_nonneg_left haverage hlargeVolume.le
    simpa only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlargeVolume.ne', one_mul] using h
  have hsmallBound : (∫ point in ball center smallRadius, function point) ≤
      factor * level * volume.real (ball center smallRadius) := by
    calc
      _ ≤ ∫ point in ball center largeRadius, function point :=
        integral_mono_measure (Measure.restrict_mono (ball_subset_ball hradii) le_rfl)
          (Eventually.of_forall hnonnegative) hlargeIntegral
      _ ≤ volume.real (ball center largeRadius) * level := hlargeBound
      _ ≤ (factor * volume.real (ball center smallRadius)) * level :=
        mul_le_mul_of_nonneg_right hvolume hlevel
      _ = _ := by ring
  rw [setAverage_eq]
  change (volume.real (ball center smallRadius))⁻¹ *
      (∫ point in ball center smallRadius, function point) ≤ factor * level
  have h := mul_le_mul_of_nonneg_left hsmallBound (inv_nonneg.mpr hsmallVolume.le)
  have hcancel : (volume.real (ball center smallRadius))⁻¹ *
      (factor * level * volume.real (ball center smallRadius)) = factor * level := by
    field_simp [hsmallVolume.ne']
  rwa [hcancel] at h

theorem enlarged_stopping_average_le
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (center : Point) (radius level : ℝ) (hradius : 0 < radius)
    (index : ℕ) (hindex : 5 ≤ index)
    (hprevious : ∀ previous < index,
      (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ previous), function point) ≤ level) :
    (⨍ point in ball center (20 * (radius * (1 / 2 : ℝ) ^ index)), function point) ≤ 8 * level := by
  let smallRadius := radius * (1 / 2 : ℝ) ^ index
  let largeRadius := radius * (1 / 2 : ℝ) ^ (index - 5)
  have hsmall : 0 < smallRadius := mul_pos hradius (pow_pos (by norm_num) index)
  have hscale : largeRadius = 32 * smallRadius := (dyadic_enlargement_control radius hradius index hindex).2
  have hradii : 20 * smallRadius ≤ largeRadius := (dyadic_enlargement_control radius hradius index hindex).1
  have hvolume : volume.real (ball center largeRadius) ≤ 8 * volume.real (ball center (20 * smallRadius)) := by
    rw [hscale, ball_volume_dilate center smallRadius 32 (by norm_num),
      ball_volume_dilate center smallRadius 20 (by norm_num)]
    have hnonnegativeVolume : 0 ≤ volume.real (ball center smallRadius) := ENNReal.toReal_nonneg
    nlinarith
  have haverage : (⨍ point in ball center largeRadius, function point) ≤ level :=
    hprevious (index - 5) (by omega)
  exact average_le_of_containing_ball function hcontinuous hnonnegative center
    (20 * smallRadius) largeRadius 8 level (mul_pos (by norm_num) hsmall) hradii
    (by norm_num) hvolume haverage

theorem first_five_averages_le_of_outer_mass
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (center : Point) (outer : Set Point) (radius level : ℝ)
    (hradius : 0 < radius) (hlevel : 0 ≤ level)
    (hcontained : ball center radius ⊆ outer)
    (hintegrable : IntegrableOn function outer)
    (hmass : (∫ point in outer, function point) ≤
      level * volume.real (ball (0 : Point) (radius / 16))) :
    ∀ index < 5,
      (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ index), function point) ≤ level := by
  intro index hindex
  let current := radius * (1 / 2 : ℝ) ^ index
  have hcurrent : 0 < current := mul_pos hradius (pow_pos (by norm_num) index)
  have hlower : radius / 16 ≤ current := by
    have hpower := pow_right_anti₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (show index ≤ 4 by omega)
    have h := mul_le_mul_of_nonneg_left hpower hradius.le
    norm_num at h
    simpa only [current, div_eq_mul_inv, one_mul] using h
  have hupper : current ≤ radius := by
    have hpower : (1 / 2 : ℝ) ^ index ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower hradius.le
  have hcurrentVolume : 0 < volume.real (ball center current) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) center hcurrent).ne' measure_ball_lt_top.ne
  have hvolume : volume.real (ball (0 : Point) (radius / 16)) ≤
      volume.real (ball center current) := by
    have htranslation : volume (ball (0 : Point) (radius / 16)) =
        volume (ball center (radius / 16)) := by simp only [EuclideanSpace.volume_ball_fin_three]
    apply ENNReal.toReal_mono measure_ball_lt_top.ne
    rw [htranslation]
    exact measure_mono (ball_subset_ball hlower)
  have hcurrentMass : (∫ point in ball center current, function point) ≤
      level * volume.real (ball center current) := by
    calc
      _ ≤ ∫ point in outer, function point :=
        integral_mono_measure
          (Measure.restrict_mono ((ball_subset_ball hupper).trans hcontained) le_rfl)
          (Eventually.of_forall hnonnegative) hintegrable
      _ ≤ level * volume.real (ball (0 : Point) (radius / 16)) := hmass
      _ ≤ _ := mul_le_mul_of_nonneg_left hvolume hlevel
  rw [setAverage_eq]
  change (volume.real (ball center current))⁻¹ *
      (∫ point in ball center current, function point) ≤ level
  have h := mul_le_mul_of_nonneg_left hcurrentMass (inv_nonneg.mpr hcurrentVolume.le)
  have hcancel : (volume.real (ball center current))⁻¹ *
      (level * volume.real (ball center current)) = level := by field_simp [hcurrentVolume.ne']
  rwa [hcancel] at h

theorem enlarged_ball_power_integral_le
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (center : Point) (radius level coefficient : ℝ)
    (hradius : 0 < radius) (hlevel : 0 < level) (hcoefficient : 0 ≤ coefficient)
    (hsmallAverage : level ≤ ⨍ point in ball center radius, function point)
    (hlargeAverage : (⨍ point in ball center (20 * radius), function point) ≤ 8 * level)
    (hreverse : (∫ point in ball center (5 * radius), function point ^ (5 / 3 : ℝ)) ≤
      coefficient * volume.real (ball center (5 * radius)) *
        (⨍ point in ball center (20 * radius), function point) ^ (5 / 3 : ℝ)) :
    (∫ point in ball center (5 * radius), function point ^ (5 / 3 : ℝ)) ≤
      8000 * coefficient * level ^ (2 / 3 : ℝ) *
        (∫ point in ball center radius, function point) := by
  have hvolume : 0 < volume.real (ball center radius) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) center hradius).ne' measure_ball_lt_top.ne
  have haverageNonnegative : 0 ≤ (⨍ point in ball center (20 * radius), function point) :=
    average_nonneg_of_ae (Eventually.of_forall hnonnegative)
  have hlargePower : (⨍ point in ball center (20 * radius), function point) ^ (5 / 3 : ℝ) ≤
      (8 * level) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow haverageNonnegative hlargeAverage (by norm_num)
  have hconstantPower : (8 : ℝ) ^ (5 / 3 : ℝ) ≤ 64 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
      (by norm_num : (5 / 3 : ℝ) ≤ 2)
    norm_num at h ⊢
  have hlevelPower : level ^ (5 / 3 : ℝ) = level ^ (2 / 3 : ℝ) * level := by
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.rpow_add_one hlevel.ne']
  have hlargePowerBound : (8 * level) ^ (5 / 3 : ℝ) ≤
      64 * (level ^ (2 / 3 : ℝ) * level) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hlevel.le, hlevelPower]
    exact mul_le_mul_of_nonneg_right hconstantPower
      (mul_nonneg (Real.rpow_nonneg hlevel.le _) hlevel.le)
  have hmass : level * volume.real (ball center radius) ≤
      ∫ point in ball center radius, function point := by
    rw [setAverage_eq] at hsmallAverage
    have h := mul_le_mul_of_nonneg_left hsmallAverage hvolume.le
    simp only [smul_eq_mul] at h
    have hcancel : volume.real (ball center radius) *
        ((volume.real (ball center radius))⁻¹ * ∫ point in ball center radius, function point) =
          ∫ point in ball center radius, function point := by
      rw [← mul_assoc, mul_inv_cancel₀ hvolume.ne', one_mul]
    rw [hcancel] at h
    simpa only [mul_comm] using h
  calc
    _ ≤ coefficient * volume.real (ball center (5 * radius)) *
        (⨍ point in ball center (20 * radius), function point) ^ (5 / 3 : ℝ) := hreverse
    _ ≤ coefficient * volume.real (ball center (5 * radius)) *
        (64 * (level ^ (2 / 3 : ℝ) * level)) :=
      mul_le_mul_of_nonneg_left (hlargePower.trans hlargePowerBound)
        (mul_nonneg hcoefficient ENNReal.toReal_nonneg)
    _ = (8000 * coefficient * level ^ (2 / 3 : ℝ)) *
        (level * volume.real (ball center radius)) := by
      rw [ball_volume_dilate center radius 5 (by norm_num)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

end JSPPenrose.StoppingScale
