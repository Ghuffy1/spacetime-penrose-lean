module

public import JSPPenrose.LocalGehring

/-! First and lower moment budgets for the power used in the Hessian estimate. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.StoppingScale

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem six_fifths_power_le_one_add_square (value : ℝ) (hvalue : 0 ≤ value) :
    value ^ (6 / 5 : ℝ) ≤ 1 + value ^ 2 := by
  by_cases hsmall : value ≤ 1
  · exact (Real.rpow_le_one hvalue hsmall (by norm_num)).trans
      (le_add_of_nonneg_right (sq_nonneg value))
  · have hpower := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hsmall)
      (by norm_num : (6 / 5 : ℝ) ≤ 2)
    rw [Real.rpow_two] at hpower
    exact hpower.trans (le_add_of_nonneg_left (by norm_num))

theorem six_fifths_power_five_thirds (value : ℝ) (hvalue : 0 ≤ value) :
    (value ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) = value ^ 2 := by
  rw [← Real.rpow_mul hvalue]
  norm_num

theorem power_moment_budgets
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (center : Point) (radius sourceBound energyBound : ℝ)
    (hsource : 0 ≤ sourceBound) (henergy : 0 ≤ energyBound)
    (henergyBound : (∫ point in ball center radius, function point ^ 2) ≤ energyBound) :
    let powered := fun point => (function point + sourceBound) ^ (6 / 5 : ℝ)
    let lowBudget := 2 * energyBound + 2 * sourceBound ^ 2 * volume.real (ball center radius)
    let massBudget := 1 + volume.real (ball center radius) + lowBudget
    Continuous powered ∧
      (∀ point, 0 ≤ powered point) ∧
      0 < massBudget ∧
      (∫ point in ball center radius, powered point) ≤ massBudget ∧
      (∫ point in ball center radius, powered point ^ (5 / 3 : ℝ)) ≤ lowBudget := by
  dsimp only
  let region := ball center radius
  have integrable_of_continuous {value : Point → ℝ} (hvalue : Continuous value) :
      IntegrableOn value region :=
    hvalue.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall center radius) isOpen_ball.measurableSet
      ball_subset_closedBall measure_ball_lt_top.ne
  have hsumContinuous : Continuous (fun point => function point + sourceBound) :=
    hcontinuous.add continuous_const
  have hpoweredContinuous : Continuous
      (fun point => (function point + sourceBound) ^ (6 / 5 : ℝ)) :=
    hsumContinuous.rpow_const (fun _ => Or.inr (by norm_num))
  have hsumNonnegative (point : Point) : 0 ≤ function point + sourceBound :=
    add_nonneg (hnonnegative point) hsource
  have hsquare : (∫ point in region, (function point + sourceBound) ^ 2) ≤
      2 * energyBound + 2 * sourceBound ^ 2 * volume.real region := by
    calc
      _ ≤ ∫ point in region, (2 * function point ^ 2 + 2 * sourceBound ^ 2) := by
        apply integral_mono (integrable_of_continuous (hsumContinuous.pow 2))
          (integrable_of_continuous ((continuous_const.mul (hcontinuous.pow 2)).add continuous_const))
        intro point
        change (function point + sourceBound)^2 ≤ 2 * function point ^ 2 + 2 * sourceBound ^ 2
        nlinarith only [sq_nonneg (function point - sourceBound)]
      _ = 2 * (∫ point in region, function point ^ 2) +
          2 * sourceBound ^ 2 * volume.real region := by
        rw [integral_add (μ := volume.restrict region)
          (f := fun x => 2 * function x ^ 2) (g := fun _ => 2 * sourceBound ^ 2)
          (integrable_of_continuous (continuous_const.mul (hcontinuous.pow 2)))
          (integrable_of_continuous continuous_const), integral_const_mul, setIntegral_const]
        simp only [smul_eq_mul]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left henergyBound (by norm_num)) le_rfl
  refine ⟨hpoweredContinuous,
    (fun point => Real.rpow_nonneg (hsumNonnegative point) _), ?_, ?_, ?_⟩
  · positivity
  · calc
      _ ≤ ∫ point in region, (1 + (function point + sourceBound) ^ 2) := by
        apply integral_mono (integrable_of_continuous hpoweredContinuous)
          (integrable_of_continuous (continuous_const.add (hsumContinuous.pow 2)))
        intro point
        exact six_fifths_power_le_one_add_square _ (hsumNonnegative point)
      _ = volume.real region + (∫ point in region, (function point + sourceBound) ^ 2) := by
        rw [integral_add (μ := volume.restrict region) (f := fun _ => (1 : ℝ))
          (g := fun x => (function x + sourceBound)^2) (integrable_of_continuous continuous_const)
          (integrable_of_continuous (hsumContinuous.pow 2)), setIntegral_const]
        simp only [smul_eq_mul, mul_one]
      _ ≤ volume.real region +
          (2 * energyBound + 2 * sourceBound ^ 2 * volume.real region) :=
        add_le_add le_rfl hsquare
      _ ≤ _ := by dsimp only [region]; linarith
  · have hidentity : (fun point => ((function point + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) =
        (fun point => (function point + sourceBound) ^ 2) := by
      funext point
      exact six_fifths_power_five_thirds _ (hsumNonnegative point)
    rw [hidentity]
    exact hsquare

theorem exists_higher_moment_bound_from_square_energy
    (coefficient : ℝ) (hcoefficient : 0 ≤ coefficient) :
    ∃ increment : ℝ, 0 < increment ∧ increment ≤ 1 / 3 ∧
      ∀ (function : Point → ℝ), Continuous function →
        (∀ point, 0 ≤ function point) →
        ∀ (center : Point) (innerRadius outerRadius sourceBound energyBound : ℝ),
          0 ≤ innerRadius → innerRadius < outerRadius →
          0 ≤ sourceBound → 0 ≤ energyBound →
          (∫ point in ball center outerRadius, function point ^ 2) ≤ energyBound →
          (∀ point radius, 0 < radius →
            ball point (4 * radius) ⊆ ball center outerRadius →
            (∫ other in ball point radius,
              ((function other + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
              coefficient * volume.real (ball point radius) *
                (⨍ other in ball point (4 * radius),
                  (function other + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) →
          (∫ point in ball center innerRadius,
            ((function point + sourceBound) ^ (6 / 5 : ℝ)) ^ ((5 / 3 : ℝ) + increment)) ≤
            2 * (8 * ((4096 / volume.real (ball (0 : Point) 1)) *
                  (1 + volume.real (ball center outerRadius) +
                    (2 * energyBound + 2 * sourceBound ^ 2 * volume.real (ball center outerRadius)))) /
                (outerRadius - innerRadius) ^ 3) ^ increment *
              (2 * energyBound + 2 * sourceBound ^ 2 * volume.real (ball center outerRadius)) := by
  obtain ⟨increment, hincrement, hincrementSmall, hgehring⟩ :=
    exists_local_higher_integrability_increment coefficient hcoefficient
  refine ⟨increment, hincrement, hincrementSmall, ?_⟩
  intro function hcontinuous hnonnegative center innerRadius outerRadius sourceBound energyBound
    hinner hradii hsource henergy henergyBound hreverse
  obtain ⟨hpowered, hnonnegativePowered, hbudgetPositive, hmass, hlow⟩ :=
    power_moment_budgets function hcontinuous hnonnegative center outerRadius sourceBound
      energyBound hsource henergy henergyBound
  have hbound := hgehring (fun point => (function point + sourceBound) ^ (6 / 5 : ℝ))
    hpowered hnonnegativePowered center innerRadius outerRadius
    (1 + volume.real (ball center outerRadius) +
      (2 * energyBound + 2 * sourceBound ^ 2 * volume.real (ball center outerRadius)))
    hinner hradii hbudgetPositive hmass hreverse
  exact hbound.trans (mul_le_mul_of_nonneg_left hlow (by positivity))

end JSPPenrose.StoppingScale
