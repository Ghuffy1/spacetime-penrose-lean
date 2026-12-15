module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The scalar consequence of weighted Sobolev and truncation energy estimates. -/

@[expose] public section

namespace JSPPenrose

theorem power_moment_bound_of_truncation_energy
    (moment energy mass coefficient ellipticity power : ℝ)
    (hmoment : 0 ≤ moment) (henergy : 0 ≤ energy) (hmass : 0 ≤ mass)
    (hcoefficient : 0 < coefficient) (hellipticity : 0 < ellipticity) (hpower : 1 < power)
    (hsobolev : moment ≤ coefficient * energy ^ power)
    (henergyBound : ellipticity * energy ^ (2 : ℕ) ≤
      moment ^ (1 / power) * mass ^ (1 - 1 / power)) :
    moment ≤ (coefficient ^ (2 / power) / ellipticity) ^ power * mass ^ (power - 1) := by
  have hpowerPositive : 0 < power := zero_lt_one.trans hpower
  have hmomentRoot : 0 ≤ moment ^ (1 / power) := Real.rpow_nonneg hmoment _
  have hsquareRootBound : moment ^ (2 / power) ≤ coefficient ^ (2 / power) * energy ^ (2 : ℕ) := by
    have h := Real.rpow_le_rpow hmoment hsobolev (by positivity : 0 ≤ 2 / power)
    rw [Real.mul_rpow hcoefficient.le (Real.rpow_nonneg henergy _), ← Real.rpow_mul henergy,
      show power * (2 / power) = (2 : ℝ) by field_simp [hpowerPositive.ne'], Real.rpow_two] at h
    exact h
  have hrootSquare : (moment ^ (1 / power)) ^ (2 : ℕ) = moment ^ (2 / power) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hmoment]
    congr 1
    ring
  have hscaledSquare := mul_le_mul_of_nonneg_left hsquareRootBound hellipticity.le
  have hscaledEnergy := mul_le_mul_of_nonneg_left henergyBound
    (Real.rpow_nonneg hcoefficient.le (2 / power))
  have hcombined : ellipticity * (moment ^ (1 / power)) ^ (2 : ℕ) ≤
      coefficient ^ (2 / power) * moment ^ (1 / power) * mass ^ (1 - 1 / power) := by
    rw [hrootSquare]
    exact hscaledSquare.trans (by simpa only [mul_left_comm, mul_assoc] using hscaledEnergy)
  have hrootBound : moment ^ (1 / power) ≤
      (coefficient ^ (2 / power) / ellipticity) * mass ^ (1 - 1 / power) := by
    by_cases hzero : moment ^ (1 / power) = 0
    · rw [hzero]
      positivity
    have hpositive : 0 < moment ^ (1 / power) := lt_of_le_of_ne hmomentRoot (Ne.symm hzero)
    have hcancel : ellipticity * moment ^ (1 / power) ≤
        coefficient ^ (2 / power) * mass ^ (1 - 1 / power) := by
      apply (mul_le_mul_iff_left₀ hpositive).mp
      simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using hcombined
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hellipticity).mpr
    nlinarith only [hcancel]
  have h := Real.rpow_le_rpow hmomentRoot hrootBound hpowerPositive.le
  rw [← Real.rpow_mul hmoment,
    show (1 / power) * power = (1 : ℝ) by field_simp [hpowerPositive.ne'], Real.rpow_one,
    Real.mul_rpow (div_nonneg (Real.rpow_nonneg hcoefficient.le _) hellipticity.le)
      (Real.rpow_nonneg hmass _), ← Real.rpow_mul hmass,
    show (1 - 1 / power) * power = power - 1 by
      field_simp [hpowerPositive.ne']
      <;> ring] at h
  exact h

end JSPPenrose
