module

public import JSPPenrose.WeightedTailMoments
public import JSPPenrose.GeometricAbsorption
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Real moment bounds and geometric-radius absorption from actual nested tail inequalities. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.WeightedTailMoments

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

def tailContraction (coefficient increment : ℝ) : ℝ :=
  increment * coefficient * (2 : ℝ) ^ ((2 / 3 : ℝ) + increment) /
    ((2 / 3 : ℝ) + increment)

theorem nested_real_moment_le
    {X : Type*} [MeasurableSpace X] (innerMeasure outerMeasure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (cutoff coefficient increment : ℝ)
    (hcutoff : 0 < cutoff) (hcoefficient : 0 ≤ coefficient) (hincrement : 0 < increment)
    (hlowFinite : (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ))
      ∂innerMeasure) ≠ ∞)
    (houterFinite : (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
      ∂outerMeasure) ≠ ∞)
    (htail : ∀ level, cutoff < level →
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂innerMeasure) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
        (∫⁻ point in {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂outerMeasure)) :
    (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
      ∂innerMeasure) ≠ ∞ ∧
    (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
      ∂innerMeasure).toReal ≤
      cutoff ^ increment *
        (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂innerMeasure).toReal +
      tailContraction coefficient increment *
        (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
          ∂outerMeasure).toReal := by
  let factor : ℝ := (2 / 3 : ℝ) + increment
  let weight : ℝ := increment * coefficient * (2 : ℝ) ^ factor
  have hfactor : 0 < factor := by dsimp only [factor]; positivity
  have hweight : 0 ≤ weight := by dsimp only [weight]; positivity
  have hpreliminary := nested_moment_le_low_moment_add_high_moment
    innerMeasure outerMeasure function hmeasurable hnonnegative cutoff coefficient (5 / 3)
    increment hcutoff hcoefficient (by norm_num) hincrement (by
      intro level hlevel
      simpa only [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] using htail level hlevel)
  have hfactorEq : (5 / 3 : ℝ) + increment - 1 = factor := by dsimp only [factor]; ring
  rw [hfactorEq] at hpreliminary
  have hrightFinite :
      ENNReal.ofReal (factor * cutoff ^ increment) *
          (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂innerMeasure) +
        ENNReal.ofReal weight *
          (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
            ∂outerMeasure) ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlowFinite,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top houterFinite⟩
  have hinnerFinite := (ENNReal.lt_top_of_mul_ne_top_right
    (ne_top_of_le_ne_top hrightFinite hpreliminary)
    (ENNReal.ofReal_pos.mpr hfactor).ne').ne
  refine ⟨hinnerFinite, ?_⟩
  have hreal := ENNReal.toReal_mono hrightFinite hpreliminary
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlowFinite)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top houterFinite),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hfactor.le,
    ENNReal.toReal_ofReal (mul_nonneg hfactor.le (Real.rpow_nonneg hcutoff.le increment)),
    ENNReal.toReal_ofReal hweight] at hreal
  apply (mul_le_mul_iff_right₀ hfactor).mp
  calc
    _ ≤ factor * cutoff ^ increment *
        (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂innerMeasure).toReal +
      weight * (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
        ∂outerMeasure).toReal := hreal
    _ = _ := by
      dsimp only [tailContraction, factor, weight]
      field_simp [hfactor.ne']
      <;> ring

theorem exists_tail_contraction_increment (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      0 ≤ tailContraction coefficient increment ∧
      tailContraction coefficient increment ≤ 1 / 8 ∧
      tailContraction coefficient increment < 1 / 4 ∧
      1 ≤ (2 : ℝ) ^ (3 * increment) ∧
      tailContraction coefficient increment * (2 : ℝ) ^ (3 * increment) ≤ 1 / 4 := by
  let increment := min (1 / 3 : ℝ) (1 / (24 * (coefficient + 1)))
  have hdenominator : 0 < 24 * (coefficient + 1) := by positivity
  have hincrement : 0 < increment := lt_min (by norm_num) (one_div_pos.mpr hdenominator)
  have hincrementSmall : increment ≤ 1 / 3 := min_le_left _ _
  have hproduct : increment * (24 * (coefficient + 1)) ≤ 1 :=
    (le_div_iff₀ hdenominator).mp (min_le_right _ _)
  have hsmallProduct : increment * coefficient ≤ 1 / 24 := by nlinarith
  have hfactor : 0 < (2 / 3 : ℝ) + increment := by positivity
  have hpower : (2 : ℝ) ^ ((2 / 3 : ℝ) + increment) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (2 / 3 : ℝ) + increment ≤ 1 by linarith)
  have hnumerator : increment * coefficient * (2 : ℝ) ^ ((2 / 3 : ℝ) + increment) ≤ 1 / 12 := by
    have h := mul_le_mul hsmallProduct hpower
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) ≤ 1 / 24)
    nlinarith only [h]
  have hratioNonnegative : 0 ≤ tailContraction coefficient increment := by
    dsimp only [tailContraction]
    positivity
  have hratio : tailContraction coefficient increment ≤ 1 / 8 := by
    dsimp only [tailContraction]
    apply (div_le_iff₀ hfactor).mpr
    nlinarith only [hnumerator, hincrement]
  have hgrowth : 1 ≤ (2 : ℝ) ^ (3 * increment) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hgrowthUpper : (2 : ℝ) ^ (3 * increment) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 3 * increment ≤ 1 by linarith)
  refine ⟨increment, hincrement, hincrementSmall, hratioNonnegative, hratio,
    hratio.trans_lt (by norm_num), hgrowth, ?_⟩
  have h := mul_le_mul hratio hgrowthUpper
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  nlinarith only [h]

theorem real_moment_bound_of_nested_tails
    {X : Type*} [MeasurableSpace X] (measures : ℕ → Measure X) (outerMeasure : Measure X)
    (hdominated : ∀ index, measures index ≤ outerMeasure)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (coefficient increment cutoffScale : ℝ)
    (hcoefficient : 0 ≤ coefficient) (hincrement : 0 < increment) (hcutoffScale : 0 < cutoffScale)
    (hgrowth : 1 ≤ (2 : ℝ) ^ (3 * increment))
    (hcontraction : tailContraction coefficient increment * (2 : ℝ) ^ (3 * increment) < 1)
    (cutoff : ℕ → ℝ) (hcutoff : ∀ index, 0 < cutoff index)
    (hcutoffBound : ∀ index, cutoff index ≤ cutoffScale * (8 : ℝ) ^ index)
    (hlowFinite : (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂outerMeasure) ≠ ∞)
    (hhighFinite : (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
      ∂outerMeasure) ≠ ∞)
    (htail : ∀ index level, cutoff index < level →
      (∫⁻ point in {point | level < function point},
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measures index) ≤
      ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
        (∫⁻ point in {point | level / 2 < function point},
          ENNReal.ofReal (function point) ∂measures (index + 1))) :
    (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
      ∂measures 0).toReal ≤
      (cutoffScale ^ increment *
        (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂outerMeasure).toReal) /
        (1 - tailContraction coefficient increment * (2 : ℝ) ^ (3 * increment)) := by
  let lowMoment := (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂outerMeasure).toReal
  let highMoment := (∫⁻ point, ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment))
    ∂outerMeasure).toReal
  let values := fun index => (∫⁻ point,
    ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measures index).toReal
  have hlow (index : ℕ) :
      (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measures index).toReal ≤ lowMoment :=
    ENNReal.toReal_mono hlowFinite (lintegral_mono' (hdominated index) le_rfl)
  have hhigh (index : ℕ) : values index ≤ highMoment :=
    ENNReal.toReal_mono hhighFinite (lintegral_mono' (hdominated index) le_rfl)
  have hpowerEight : (8 : ℝ) ^ increment = (2 : ℝ) ^ (3 * increment) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcutoffPower (index : ℕ) : cutoff index ^ increment ≤
      cutoffScale ^ increment * ((2 : ℝ) ^ (3 * increment)) ^ index := by
    calc
      _ ≤ (cutoffScale * (8 : ℝ) ^ index) ^ increment :=
        Real.rpow_le_rpow (hcutoff index).le (hcutoffBound index) hincrement.le
      _ = cutoffScale ^ increment * ((2 : ℝ) ^ (3 * increment)) ^ index := by
        rw [Real.mul_rpow hcutoffScale.le (by positivity),
          ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 8), hpowerEight]
  have hstep (index : ℕ) : values index ≤ tailContraction coefficient increment * values (index + 1) +
      (cutoffScale ^ increment * lowMoment) * ((2 : ℝ) ^ (3 * increment)) ^ index := by
    have h := nested_real_moment_le (measures index) (measures (index + 1))
      function hmeasurable hnonnegative (cutoff index) coefficient increment
      (hcutoff index) hcoefficient hincrement
      (ne_top_of_le_ne_top hlowFinite (lintegral_mono' (hdominated index) le_rfl))
      (ne_top_of_le_ne_top hhighFinite (lintegral_mono' (hdominated (index + 1)) le_rfl))
      (htail index)
    calc
      values index ≤ cutoff index ^ increment *
          (∫⁻ point, ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measures index).toReal +
        tailContraction coefficient increment * values (index + 1) := h.2
      _ ≤ (cutoffScale ^ increment * ((2 : ℝ) ^ (3 * increment)) ^ index) * lowMoment +
          tailContraction coefficient increment * values (index + 1) :=
        add_le_add (mul_le_mul (hcutoffPower index) (hlow index) ENNReal.toReal_nonneg
          (mul_nonneg (Real.rpow_nonneg hcutoffScale.le _) (by positivity))) le_rfl
      _ = _ := by ring
  exact GeometricAbsorption.first_value_le_geometric_forcing values
    (cutoffScale ^ increment * lowMoment) (tailContraction coefficient increment)
    ((2 : ℝ) ^ (3 * increment)) highMoment
    (mul_nonneg (Real.rpow_nonneg hcutoffScale.le _) ENNReal.toReal_nonneg)
    (by dsimp only [tailContraction]; positivity) hgrowth hcontraction
    ENNReal.toReal_nonneg hhigh hstep

theorem exists_uniform_nested_ball_moment_bound
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      tailContraction coefficient increment < 1 / 4 ∧
      ∀ {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
        (measure : Measure E) (function : E → ℝ), Measurable function →
        (∀ point, 0 ≤ function point) → ∀ (center : E)
        (innerRadius outerRadius cutoffCoefficient : ℝ),
        0 ≤ innerRadius → innerRadius < outerRadius → 0 < cutoffCoefficient →
        (∫⁻ point in ball center outerRadius,
          ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) ≠ ∞ →
        (∫⁻ point in ball center outerRadius,
          ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure) ≠ ∞ →
        ∀ (cutoff : ℝ → ℝ → ℝ),
        (∀ first second, innerRadius ≤ first → first < second → second ≤ outerRadius →
          0 < cutoff first second) →
        (∀ first second, innerRadius ≤ first → first < second → second ≤ outerRadius →
          cutoff first second ≤ cutoffCoefficient / (second - first) ^ 3) →
        (∀ first second, innerRadius ≤ first → first < second → second ≤ outerRadius →
          ∀ level, cutoff first second < level →
            (∫⁻ point in ball center first ∩ {point | level < function point},
              ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure) ≤
            ENNReal.ofReal coefficient * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
              (∫⁻ point in ball center second ∩ {point | level / 2 < function point},
                ENNReal.ofReal (function point) ∂measure)) →
        (∫⁻ point in ball center innerRadius,
          ENNReal.ofReal (function point ^ ((5 / 3 : ℝ) + increment)) ∂measure).toReal ≤
          2 * (8 * cutoffCoefficient / (outerRadius - innerRadius) ^ 3) ^ increment *
            (∫⁻ point in ball center outerRadius,
              ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure).toReal := by
  obtain ⟨increment, hincrement, hincrementSmall, hratioNonnegative, hratio,
    hratioSmall, hgrowth, hcontraction⟩ :=
      exists_tail_contraction_increment coefficient hcoefficient
  refine ⟨increment, hincrement, hincrementSmall, hratioSmall, ?_⟩
  intro E _ _ _ measure function hmeasurable hnonnegative center innerRadius outerRadius
    cutoffCoefficient hinner houter hcutoffCoefficient hlowFinite hhighFinite
    cutoff hcutoff hcutoffBound htail
  let gap := outerRadius - innerRadius
  have hgap : 0 < gap := sub_pos.mpr houter
  let radii := fun index : ℕ => outerRadius - gap / (2 : ℝ) ^ index
  have hpowerPositive (index : ℕ) : 0 < (2 : ℝ) ^ index := pow_pos (by norm_num) index
  have hradii (index : ℕ) : innerRadius ≤ radii index ∧ radii index < outerRadius := by
    have hpow := one_le_pow₀ (n := index) (by norm_num : (1 : ℝ) ≤ 2)
    have hquotient : gap / (2 : ℝ) ^ index ≤ gap :=
      (div_le_iff₀ (hpowerPositive index)).mpr (by nlinarith)
    have hquotientPositive : 0 < gap / (2 : ℝ) ^ index := div_pos hgap (hpowerPositive index)
    dsimp only [radii, gap] at hquotient hquotientPositive ⊢
    constructor <;> linarith
  have hstepGap (index : ℕ) : radii (index + 1) - radii index =
      gap / ((2 : ℝ) ^ index * 2) := by
    dsimp only [radii]
    rw [pow_succ]
    field_simp [(hpowerPositive index).ne']
    <;> ring
  have hincreasing (index : ℕ) : radii index < radii (index + 1) := by
    apply sub_pos.mp
    rw [hstepGap]
    exact div_pos hgap (mul_pos (hpowerPositive index) (by norm_num))
  let cutoffScale := 8 * cutoffCoefficient / gap ^ 3
  have hcutoffScale : 0 < cutoffScale := by dsimp only [cutoffScale]; positivity
  have hcutoffScaleBound (index : ℕ) :
      cutoff (radii index) (radii (index + 1)) ≤ cutoffScale * (8 : ℝ) ^ index := by
    have h := hcutoffBound (radii index) (radii (index + 1))
      (hradii index).1 (hincreasing index) (hradii (index + 1)).2.le
    have hpowers : ((2 : ℝ) ^ index) ^ 3 = (8 : ℝ) ^ index := by
      rw [← pow_mul, Nat.mul_comm index 3, pow_mul] <;> norm_num
    have hidentity : cutoffCoefficient / (radii (index + 1) - radii index) ^ 3 =
        cutoffScale * (8 : ℝ) ^ index := by
      rw [hstepGap, div_pow, mul_pow, hpowers]
      dsimp only [cutoffScale]
      field_simp [hgap.ne', pow_ne_zero index (by norm_num : (8 : ℝ) ≠ 0)]
      <;> ring
    exact h.trans_eq hidentity
  have hbound := real_moment_bound_of_nested_tails
    (fun index => measure.restrict (ball center (radii index)))
    (measure.restrict (ball center outerRadius))
    (fun index => Measure.restrict_mono (ball_subset_ball (hradii index).2.le) le_rfl)
    function hmeasurable hnonnegative coefficient increment cutoffScale hcoefficient
    hincrement hcutoffScale hgrowth (hcontraction.trans_lt (by norm_num))
    (fun index => cutoff (radii index) (radii (index + 1)))
    (fun index => hcutoff (radii index) (radii (index + 1))
      (hradii index).1 (hincreasing index) (hradii (index + 1)).2.le)
    hcutoffScaleBound hlowFinite hhighFinite (by
      intro index level hlevel
      have h := htail (radii index) (radii (index + 1)) (hradii index).1
        (hincreasing index) (hradii (index + 1)).2.le level hlevel
      simpa only [Measure.restrict_restrict (measurableSet_lt measurable_const hmeasurable),
        Set.inter_comm] using h)
  have hzero : radii 0 = innerRadius := by dsimp only [radii, gap]; ring
  rw [hzero] at hbound
  have hlarge : 1 / 2 ≤ 1 - tailContraction coefficient increment * (2 : ℝ) ^ (3 * increment) := by
    linarith
  have hcoefficientNonnegative : 0 ≤ cutoffScale ^ increment *
      (∫⁻ point in ball center outerRadius,
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure).toReal :=
    mul_nonneg (Real.rpow_nonneg hcutoffScale.le _) ENNReal.toReal_nonneg
  have habsorbed := div_le_div_of_nonneg_left hcoefficientNonnegative
    (by norm_num : (0 : ℝ) < 1 / 2) hlarge
  have hhalf : (cutoffScale ^ increment *
      (∫⁻ point in ball center outerRadius,
        ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure).toReal) / (1 / 2 : ℝ) =
      2 * cutoffScale ^ increment *
        (∫⁻ point in ball center outerRadius,
          ENNReal.ofReal (function point ^ (5 / 3 : ℝ)) ∂measure).toReal := by ring
  simpa only [cutoffScale, gap] using hbound.trans (habsorbed.trans_eq hhalf)

end JSPPenrose.WeightedTailMoments
