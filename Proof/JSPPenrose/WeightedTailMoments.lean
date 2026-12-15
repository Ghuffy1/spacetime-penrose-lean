module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Weighted tail identities for the higher-integrability argument. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.WeightedTailMoments

open Filter MeasureTheory Set
open scoped ENNReal

theorem moment_eq_weighted_tail
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (power increment : ℝ) (hpower : 0 ≤ power) (hincrement : 0 < increment) :
    (∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂measure) =
      ENNReal.ofReal increment *
        ∫⁻ level in Ioi (0 : ℝ),
          (∫⁻ point in {point | level < function point},
            ENNReal.ofReal (function point ^ power) ∂measure) *
              ENNReal.ofReal (level ^ (increment - 1)) := by
  let density : X → ℝ≥0∞ := fun point => ENNReal.ofReal (function point ^ power)
  let weighted : Measure X := measure.withDensity density
  have hdensity : Measurable density := (hmeasurable.pow_const power).ennreal_ofReal
  have hweightedNonnegative : 0 ≤ᵐ[weighted] function :=
    Eventually.of_forall hnonnegative
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul weighted
    hweightedNonnegative hmeasurable.aemeasurable hincrement
  have hleft : (∫⁻ point, ENNReal.ofReal (function point ^ increment) ∂weighted) =
      ∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂measure := by
    rw [lintegral_withDensity_eq_lintegral_mul measure hdensity
      (hmeasurable.pow_const increment).ennreal_ofReal]
    apply lintegral_congr
    intro point
    change ENNReal.ofReal (function point ^ power) *
      ENNReal.ofReal (function point ^ increment) =
        ENNReal.ofReal (function point ^ (power + increment))
    rw [Real.rpow_add_of_nonneg (hnonnegative point) hpower hincrement.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hnonnegative point) power)]
  have htail (level : ℝ) : weighted {point | level < function point} =
      ∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ power) ∂measure :=
    withDensity_apply density (measurableSet_lt measurable_const hmeasurable)
  rw [hleft] at hlayer
  simpa only [htail] using hlayer

theorem first_weighted_moment_eq_dilated_tail
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (power : ℝ) (hpower : 0 < power) :
    ENNReal.ofReal ((2 : ℝ) ^ power) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (power + 1)) ∂measure) =
      ENNReal.ofReal power *
        ∫⁻ level in Ioi (0 : ℝ),
          (∫⁻ point in {point | level / 2 < function point},
            ENNReal.ofReal (function point) ∂measure) *
              ENNReal.ofReal (level ^ (power - 1)) := by
  let density : X → ℝ≥0∞ := fun point => ENNReal.ofReal (function point)
  let weighted : Measure X := measure.withDensity density
  have hdensity : Measurable density := hmeasurable.ennreal_ofReal
  have hdilated : Measurable (fun point => 2 * function point) :=
    measurable_const.mul hmeasurable
  have hnonnegativeDilated : 0 ≤ᵐ[weighted] (fun point => 2 * function point) :=
    Eventually.of_forall fun point => mul_nonneg (by norm_num) (hnonnegative point)
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul weighted
    hnonnegativeDilated hdilated.aemeasurable hpower
  have hleft : (∫⁻ point, ENNReal.ofReal ((2 * function point) ^ power) ∂weighted) =
      ENNReal.ofReal ((2 : ℝ) ^ power) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (power + 1)) ∂measure) := by
    rw [lintegral_withDensity_eq_lintegral_mul measure hdensity
      (hdilated.pow_const power).ennreal_ofReal]
    calc
      _ = ∫⁻ point, ENNReal.ofReal ((2 : ℝ) ^ power) *
          ENNReal.ofReal (function point ^ (power + 1)) ∂measure := by
        apply lintegral_congr
        intro point
        change ENNReal.ofReal (function point) *
          ENNReal.ofReal ((2 * function point) ^ power) = _
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hnonnegative point),
          Real.rpow_add_of_nonneg (hnonnegative point) hpower.le zero_le_one,
          Real.rpow_one]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) power),
          ENNReal.ofReal_mul (Real.rpow_nonneg (hnonnegative point) power)]
        ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have htail (level : ℝ) : weighted {point | level < 2 * function point} =
      ∫⁻ point in {point | level / 2 < function point},
        ENNReal.ofReal (function point) ∂measure := by
    rw [withDensity_apply density (measurableSet_lt measurable_const hdilated)]
    have hset : {point | level < 2 * function point} =
        {point | level / 2 < function point} := by
      ext point
      change (level < 2 * function point) ↔ (level / 2 < function point)
      constructor <;> intro h <;> linarith
    rw [hset]
  rw [hleft] at hlayer
  simpa only [htail] using hlayer

theorem integral_power_weight (cutoff increment : ℝ)
    (hcutoff : 0 < cutoff) (hincrement : 0 < increment) :
    (∫⁻ level in Ioc (0 : ℝ) cutoff, ENNReal.ofReal (level ^ (increment - 1))) =
      ENNReal.ofReal (cutoff ^ increment / increment) := by
  have hexponent : -1 < increment - 1 := by linarith
  have hinterval : IntervalIntegrable (fun level : ℝ => level ^ (increment - 1))
      volume 0 cutoff := intervalIntegral.intervalIntegrable_rpow' hexponent
  have hnonnegative : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) cutoff)]
      (fun level => level ^ (increment - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with level hlevel
    exact Real.rpow_nonneg hlevel.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hinterval.1 hnonnegative,
    ← intervalIntegral.integral_of_le hcutoff.le]
  have hvalue : (∫ level : ℝ in 0..cutoff, level ^ (increment - 1)) =
      cutoff ^ increment / increment := by
    rw [integral_rpow (Or.inl hexponent)]
    simp only [sub_add_cancel, Real.zero_rpow hincrement.ne', sub_zero]
  rw [hvalue]

theorem low_level_tail_bound
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (cutoff power increment : ℝ)
    (hcutoff : 0 < cutoff) (hincrement : 0 < increment) :
    (∫⁻ level in Ioc (0 : ℝ) cutoff,
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ power) ∂measure) *
          ENNReal.ofReal (level ^ (increment - 1))) ≤
      ENNReal.ofReal (cutoff ^ increment / increment) *
        (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) := by
  calc
    _ ≤ ∫⁻ level in Ioc (0 : ℝ) cutoff,
        (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) *
          ENNReal.ofReal (level ^ (increment - 1)) := by
      apply lintegral_mono
      intro level
      exact mul_le_mul_left (setLIntegral_le_lintegral _ _) _
    _ = (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) *
        (∫⁻ level in Ioc (0 : ℝ) cutoff, ENNReal.ofReal (level ^ (increment - 1))) :=
      lintegral_const_mul _ ((measurable_id.pow_const (increment - 1)).ennreal_ofReal)
    _ = _ := by rw [integral_power_weight cutoff increment hcutoff hincrement, mul_comm]

theorem nested_moment_le_low_moment_add_high_moment
    {X : Type*} [MeasurableSpace X] (innerMeasure outerMeasure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (cutoff coefficient power increment : ℝ)
    (hcutoff : 0 < cutoff) (hcoefficient : 0 ≤ coefficient)
    (hpower : 1 < power) (hincrement : 0 < increment)
    (htail : ∀ level, cutoff < level →
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ power) ∂innerMeasure) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
        (∫⁻ point in {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂outerMeasure)) :
    ENNReal.ofReal (power + increment - 1) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂innerMeasure) ≤
      ENNReal.ofReal ((power + increment - 1) * cutoff ^ increment) *
        (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂innerMeasure) +
      ENNReal.ofReal (increment * coefficient * (2 : ℝ) ^ (power + increment - 1)) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂outerMeasure) := by
  let lowMoment := ∫⁻ point, ENNReal.ofReal (function point ^ power) ∂innerMeasure
  let highMoment := ∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂innerMeasure
  let outerHighMoment := ∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂outerMeasure
  let tailIntegrand := fun level : ℝ =>
    (∫⁻ point in {point | level < function point},
      ENNReal.ofReal (function point ^ power) ∂innerMeasure) *
        ENNReal.ofReal (level ^ (increment - 1))
  let firstTailIntegrand := fun level : ℝ =>
    (∫⁻ point in {point | level / 2 < function point},
      ENNReal.ofReal (function point) ∂outerMeasure) *
        ENNReal.ofReal (level ^ (power + increment - 2))
  let firstTail := ∫⁻ level in Ioi (0 : ℝ), firstTailIntegrand level
  have hpowerPositive : 0 < power := zero_lt_one.trans hpower
  have hcombined : 0 < power + increment - 1 := by linarith
  have hfirstTail : ENNReal.ofReal (power + increment - 1) * firstTail =
      ENNReal.ofReal ((2 : ℝ) ^ (power + increment - 1)) * outerHighMoment := by
    have h := first_weighted_moment_eq_dilated_tail outerMeasure function hmeasurable
      hnonnegative (power + increment - 1) hcombined
    simpa only [firstTail, firstTailIntegrand, outerHighMoment,
      show power + increment - 1 + 1 = power + increment by ring,
      show power + increment - 1 - 1 = power + increment - 2 by ring] using h.symm
  have hlow : (∫⁻ level in Ioc (0 : ℝ) cutoff, tailIntegrand level) ≤
      ENNReal.ofReal (cutoff ^ increment / increment) * lowMoment :=
    low_level_tail_bound innerMeasure function cutoff power increment hcutoff hincrement
  have hhigh : (∫⁻ level in Ioi cutoff, tailIntegrand level) ≤
      ENNReal.ofReal coefficient * firstTail := by
    calc
      _ ≤ ∫⁻ level in Ioi cutoff, ENNReal.ofReal coefficient * firstTailIntegrand level := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro level hlevel
        have hpositive : 0 < level := hcutoff.trans hlevel
        have hweights : ENNReal.ofReal (level ^ (power - 1)) *
            ENNReal.ofReal (level ^ (increment - 1)) =
            ENNReal.ofReal (level ^ (power + increment - 2)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpositive.le _),
            ← Real.rpow_add hpositive,
            show (power - 1) + (increment - 1) = power + increment - 2 by ring]
        calc
          _ ≤ (ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
              (∫⁻ point in {point | level / 2 < function point},
                ENNReal.ofReal (function point) ∂outerMeasure)) *
                  ENNReal.ofReal (level ^ (increment - 1)) :=
            mul_le_mul_left (htail level hlevel) _
          _ = _ := by
            dsimp only [firstTailIntegrand]
            calc
              _ = ENNReal.ofReal coefficient *
                  (∫⁻ point in {point | level / 2 < function point},
                    ENNReal.ofReal (function point) ∂outerMeasure) *
                    (ENNReal.ofReal (level ^ (power - 1)) *
                      ENNReal.ofReal (level ^ (increment - 1))) := by ring
              _ = _ := by rw [hweights]; ring
      _ = ENNReal.ofReal coefficient *
          (∫⁻ level in Ioi cutoff, firstTailIntegrand level) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right
        (lintegral_mono_set (fun _ hlevel => hcutoff.trans hlevel)) _
  have hsplit : highMoment = ENNReal.ofReal increment *
      ((∫⁻ level in Ioc (0 : ℝ) cutoff, tailIntegrand level) +
        ∫⁻ level in Ioi cutoff, tailIntegrand level) := by
    dsimp only [highMoment, tailIntegrand]
    rw [moment_eq_weighted_tail innerMeasure function hmeasurable hnonnegative
      power increment hpowerPositive.le hincrement]
    rw [← Ioc_union_Ioi_eq_Ioi hcutoff.le, lintegral_union measurableSet_Ioi]
    exact Set.disjoint_left.mpr fun _ hlowLevel hhighLevel =>
      (not_lt_of_ge hlowLevel.2) hhighLevel
  have hmoment : highMoment ≤ ENNReal.ofReal (cutoff ^ increment) * lowMoment +
      ENNReal.ofReal (increment * coefficient) * firstTail := by
    rw [hsplit]
    calc
      _ ≤ ENNReal.ofReal increment *
          (ENNReal.ofReal (cutoff ^ increment / increment) * lowMoment +
            ENNReal.ofReal coefficient * firstTail) :=
        mul_le_mul_right (add_le_add hlow hhigh) _
      _ = _ := by
        rw [mul_add]
        have hcancel : ENNReal.ofReal increment *
            ENNReal.ofReal (cutoff ^ increment / increment) =
              ENNReal.ofReal (cutoff ^ increment) := by
          rw [← ENNReal.ofReal_mul hincrement.le]
          congr 1
          field_simp [hincrement.ne']
        rw [← mul_assoc, hcancel, ← mul_assoc,
          ← ENNReal.ofReal_mul hincrement.le]
  calc
    _ ≤ ENNReal.ofReal (power + increment - 1) *
        (ENNReal.ofReal (cutoff ^ increment) * lowMoment +
          ENNReal.ofReal (increment * coefficient) * firstTail) :=
      mul_le_mul_right hmoment _
    _ = _ := by
      rw [mul_add]
      calc
        _ = (ENNReal.ofReal (power + increment - 1) *
              ENNReal.ofReal (cutoff ^ increment)) * lowMoment +
            ENNReal.ofReal (increment * coefficient) *
              (ENNReal.ofReal (power + increment - 1) * firstTail) := by ring
        _ = _ := by
          rw [hfirstTail, ← ENNReal.ofReal_mul hcombined.le, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ increment * coefficient)]

theorem moment_le_low_moment_add_high_moment
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (cutoff coefficient power increment : ℝ)
    (hcutoff : 0 < cutoff) (hcoefficient : 0 ≤ coefficient)
    (hpower : 1 < power) (hincrement : 0 < increment)
    (htail : ∀ level, cutoff < level →
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ power) ∂measure) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (power - 1)) *
        (∫⁻ point in {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂measure)) :
    ENNReal.ofReal (power + increment - 1) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂measure) ≤
      ENNReal.ofReal ((power + increment - 1) * cutoff ^ increment) *
        (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) +
      ENNReal.ofReal (increment * coefficient * (2 : ℝ) ^ (power + increment - 1)) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (power + increment)) ∂measure) := by
  exact nested_moment_le_low_moment_add_high_moment measure measure function hmeasurable
    hnonnegative cutoff coefficient power increment hcutoff hcoefficient hpower hincrement htail

theorem higher_moment_le_of_tail_bound
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (cutoff coefficient increment : ℝ)
    (hcutoff : 0 < cutoff) (hcoefficient : 0 ≤ coefficient)
    (hincrement : 0 < increment) (hincrementSmall : increment ≤ 1 / 3)
    (habsorb : increment * coefficient ≤ 1 / 6)
    (hfinite : (∫⁻ point,
      ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≠ ∞)
    (htail : ∀ level, cutoff < level →
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
        (∫⁻ point in {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂measure)) :
    (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≤
      ENNReal.ofReal (2 * cutoff ^ increment) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) := by
  let highMoment := ∫⁻ point,
    ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure
  let lowMoment := ∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure
  by_cases hlowInfinite : lowMoment = ∞
  · have hpositive : 0 < 2 * cutoff ^ increment :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hcutoff increment)
    change highMoment ≤ ENNReal.ofReal (2 * cutoff ^ increment) * lowMoment
    rw [hlowInfinite, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hpositive))]
    exact le_top
  have hpreliminary := moment_le_low_moment_add_high_moment measure function hmeasurable
    hnonnegative cutoff coefficient (5 / 3) increment hcutoff hcoefficient
    (by norm_num) hincrement (by
      intro level hlevel
      simpa only [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] using htail level hlevel)
  let factor : ℝ := (5 / 3 : ℝ) + increment - 1
  have hfactor : 0 < factor := by dsimp only [factor]; linarith
  have hfactorUpper : factor ≤ 1 := by dsimp only [factor]; linarith
  have htwoPower : (2 : ℝ) ^ factor ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfactorUpper
  have hweight : increment * coefficient * (2 : ℝ) ^ factor ≤ factor / 2 := by
    have hproduct : increment * coefficient * (2 : ℝ) ^ factor ≤
        (1 / 6 : ℝ) * 2 :=
      mul_le_mul habsorb htwoPower
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num)
    dsimp only [factor] at hproduct ⊢
    linarith
  have hpowerNonnegative : 0 ≤ cutoff ^ increment := Real.rpow_nonneg hcutoff.le _
  have hweightNonnegative : 0 ≤ increment * coefficient * (2 : ℝ) ^ factor := by positivity
  have hrightFinite :
      ENNReal.ofReal (factor * cutoff ^ increment) * lowMoment +
        ENNReal.ofReal (increment * coefficient * (2 : ℝ) ^ factor) * highMoment ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlowInfinite,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite⟩
  have hreal := ENNReal.toReal_mono hrightFinite hpreliminary
  change (ENNReal.ofReal factor * highMoment).toReal ≤
    (ENNReal.ofReal (factor * cutoff ^ increment) * lowMoment +
      ENNReal.ofReal (increment * coefficient * (2 : ℝ) ^ factor) * highMoment).toReal at hreal
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlowInfinite)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hfactor.le,
    ENNReal.toReal_ofReal (mul_nonneg hfactor.le hpowerNonnegative),
    ENNReal.toReal_ofReal hweightNonnegative] at hreal
  have hproductBound := mul_le_mul_of_nonneg_right hweight (ENNReal.toReal_nonneg (a := highMoment))
  have hrealBound : highMoment.toReal ≤ (2 * cutoff ^ increment) * lowMoment.toReal := by
    nlinarith only [hreal, hproductBound, hfactor]
  change highMoment ≤ ENNReal.ofReal (2 * cutoff ^ increment) * lowMoment
  apply (ENNReal.toReal_le_toReal hfinite
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlowInfinite)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * cutoff ^ increment)]
    using hrealBound

theorem exists_uniform_higher_moment_exponent
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) :
    ∃ increment > (0 : ℝ), increment ≤ 1 / 3 ∧
      ∀ {X : Type*} [MeasurableSpace X] (measure : Measure X)
        (function : X → ℝ), Measurable function → (∀ point, 0 ≤ function point) →
      ∀ cutoff > (0 : ℝ),
      (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≠ ∞ →
      (∀ level, cutoff < level →
        (∫⁻ point in {point | level < function point},
          ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) ≤
        ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
          (∫⁻ point in {point | level / 2 < function point},
            ENNReal.ofReal (function point) ∂measure)) →
      (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≤
        ENNReal.ofReal (2 * cutoff ^ increment) *
          (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) := by
  let increment := min (1 / 3 : ℝ) (1 / (6 * (coefficient + 1)))
  have hdenominator : 0 < 6 * (coefficient + 1) := by positivity
  have hincrement : 0 < increment := lt_min (by norm_num) (one_div_pos.mpr hdenominator)
  have hincrementSmall : increment ≤ 1 / 3 := min_le_left _ _
  have hproduct : increment * (6 * (coefficient + 1)) ≤ 1 :=
    (le_div_iff₀ hdenominator).mp (min_le_right _ _)
  have habsorb : increment * coefficient ≤ 1 / 6 := by
    nlinarith
  refine ⟨increment, hincrement, hincrementSmall, ?_⟩
  intro X _ measure function hmeasurable hnonnegative cutoff hcutoff hfinite htail
  exact higher_moment_le_of_tail_bound measure function hmeasurable hnonnegative
    cutoff coefficient increment hcutoff hcoefficient hincrement hincrementSmall habsorb hfinite htail

theorem higher_moment_le_of_bounded_function
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (maximum : ℝ) (hmaximum : 0 ≤ maximum) (hbounded : ∀ point, function point ≤ maximum)
    (cutoff coefficient increment : ℝ)
    (hcutoff : 0 < cutoff) (hcoefficient : 0 ≤ coefficient)
    (hincrement : 0 < increment) (hincrementSmall : increment ≤ 1 / 3)
    (habsorb : increment * coefficient ≤ 1 / 6)
    (htail : ∀ level, cutoff < level →
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
        (∫⁻ point in {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂measure)) :
    (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≤
      ENNReal.ofReal (2 * cutoff ^ increment) *
        (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) := by
  have hfinite : (∫⁻ point,
      ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≠ ∞ := by
    apply ne_of_lt (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal measure ?_)
    refine ⟨⟨maximum ^ ((5 / 3 : ℝ) + increment), Real.rpow_nonneg hmaximum _⟩, ?_⟩
    intro point
    apply ENNReal.ofReal_le_coe.mpr
    exact
      (Real.rpow_le_rpow (hnonnegative point) (hbounded point) (by positivity))
  exact higher_moment_le_of_tail_bound measure function hmeasurable hnonnegative cutoff coefficient
    increment hcutoff hcoefficient hincrement hincrementSmall habsorb hfinite htail

end JSPPenrose.WeightedTailMoments
