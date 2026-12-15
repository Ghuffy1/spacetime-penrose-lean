module

public import JSPPenrose.MorreyPotentialMoment
public import JSPPenrose.MorreyH01Sobolev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Radius scaling of the explicit power-tail moment coefficient. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory Metric

private theorem sqrt_scaled_rpow
    (coefficient radius exponent : ℝ) (hcoefficient : 0 < coefficient) (hradius : 0 < radius) :
    (Real.sqrt (coefficient * radius ^ (-1 : ℝ))) ^ exponent =
      coefficient ^ (exponent / 2) * radius ^ (-exponent / 2) := by
  rw [Real.sqrt_eq_rpow,
    ← Real.rpow_mul (mul_nonneg hcoefficient.le (Real.rpow_nonneg hradius.le _)),
    Real.mul_rpow hcoefficient.le (Real.rpow_nonneg hradius.le _),
    ← Real.rpow_mul hradius.le]
  congr 1 <;> congr 1 <;> ring

theorem balanced_morrey_moment_scale
    (farConstant nearConstant radius bound beta epsilon power : ℝ)
    (hfar : 0 < farConstant) (hradius : 0 < radius) (hepsilon : 0 < 1 + epsilon) :
    let tailExponent := 2 + 2 * beta / (1 + epsilon)
    let threshold := Real.sqrt (farConstant * radius ^ (-1 : ℝ))
    threshold ^ power * (bound * radius ^ (1 + beta)) +
        power * (4 * (nearConstant * bound) *
          (farConstant * radius ^ epsilon) ^ (beta / (1 + epsilon))) *
          threshold ^ (power - tailExponent) / (tailExponent - power) =
      bound * radius ^ (1 + beta - power / 2) *
        (farConstant ^ (power / 2) +
          (4 * power * nearConstant * farConstant ^ (power / 2 - 1)) / (tailExponent - power)) := by
  let tailExponent := 2 + 2 * beta / (1 + epsilon)
  let threshold := Real.sqrt (farConstant * radius ^ (-1 : ℝ))
  have hlow : threshold ^ power * (bound * radius ^ (1 + beta)) =
      bound * radius ^ (1 + beta - power / 2) * farConstant ^ (power / 2) := by
    rw [sqrt_scaled_rpow farConstant radius power hfar hradius]
    calc
      _ = bound * (radius ^ (-power / 2) * radius ^ (1 + beta)) *
          farConstant ^ (power / 2) := by ring
      _ = _ := by
        rw [← Real.rpow_add hradius,
          show -power / 2 + (1 + beta) = 1 + beta - power / 2 by ring]
  have hfarPower : (farConstant * radius ^ epsilon) ^ (beta / (1 + epsilon)) =
      farConstant ^ (beta / (1 + epsilon)) * radius ^ (epsilon * (beta / (1 + epsilon))) := by
    rw [Real.mul_rpow hfar.le (Real.rpow_nonneg hradius.le _), ← Real.rpow_mul hradius.le]
  have hcoefficientExponent : beta / (1 + epsilon) + (power - tailExponent) / 2 = power / 2 - 1 := by
    dsimp only [tailExponent]
    field_simp [hepsilon.ne']
    <;> ring
  have hradiusExponent : epsilon * (beta / (1 + epsilon)) - (power - tailExponent) / 2 =
      1 + beta - power / 2 := by
    dsimp only [tailExponent]
    field_simp [hepsilon.ne']
    <;> ring
  have hhigh :
      power * (4 * (nearConstant * bound) *
          (farConstant * radius ^ epsilon) ^ (beta / (1 + epsilon))) *
          threshold ^ (power - tailExponent) / (tailExponent - power) =
        bound * radius ^ (1 + beta - power / 2) *
          (4 * power * nearConstant * farConstant ^ (power / 2 - 1)) / (tailExponent - power) := by
    rw [hfarPower, sqrt_scaled_rpow farConstant radius (power - tailExponent) hfar hradius]
    calc
      _ = (4 * power * nearConstant * bound) *
          (farConstant ^ (beta / (1 + epsilon)) * farConstant ^ ((power - tailExponent) / 2)) *
          (radius ^ (epsilon * (beta / (1 + epsilon))) * radius ^ (-(power - tailExponent) / 2)) /
          (tailExponent - power) := by ring
      _ = _ := by
        rw [← Real.rpow_add hfar, ← Real.rpow_add hradius, hcoefficientExponent,
          show epsilon * (beta / (1 + epsilon)) + -(power - tailExponent) / 2 =
              1 + beta - power / 2 by linarith only [hradiusExponent]]
        ring
  dsimp only
  rw [hlow, hhigh]
  ring

theorem raw_far_coefficient_scale
    (radius epsilon : ℝ) (hradius : 0 < radius) :
    4 * (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) =
      (32 * (Real.pi * 4 / 3) / (1 - (1 / 2 : ℝ) ^ epsilon)) * radius ^ epsilon := by
  have htwo : (2 : ℝ) ^ (3 - epsilon) * (2 : ℝ) ^ epsilon = 8 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
    change (2 : ℝ)^((3 : ℕ) : ℝ) = 8
    rw [Real.rpow_natCast]
    norm_num
  calc
    _ = 4 * ((2 : ℝ) ^ (3 - epsilon) * (2 : ℝ) ^ epsilon) * (Real.pi * 4 / 3) /
        (1 - (1 / 2 : ℝ) ^ epsilon) * radius ^ epsilon := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hradius.le]
      ring
    _ = _ := by rw [htwo]; ring

theorem morrey_potential_threshold_scale
    (radius epsilon : ℝ) (hradius : 0 < radius) :
    Real.sqrt ((4 * (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon))) * radius ^ (-(1 + epsilon))) =
      Real.sqrt ((32 * (Real.pi * 4 / 3) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
        radius ^ (-1 : ℝ)) := by
  rw [raw_far_coefficient_scale radius epsilon hradius, mul_assoc,
    ← Real.rpow_add hradius,
    show epsilon + -(1 + epsilon) = (-1 : ℝ) by ring]

theorem morrey_trace_mean_bound_scale
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (hradius : 0 < radius) :
    Real.sqrt ((volume.real (ball center radius))⁻¹ * (2 * radius ^ (2 : ℕ))) =
      Real.sqrt ((2 / (Real.pi * 4 / 3)) * radius ^ (-1 : ℝ)) := by
  have homega : Real.pi * 4 / 3 ≠ 0 := by positivity
  have hvolume : volume.real (ball center radius) =
      (Real.pi * 4 / 3) * radius ^ (3 : ℕ) := by
    simp only [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  rw [hvolume]
  apply congrArg Real.sqrt
  rw [Real.rpow_neg_one]
  field_simp [hradius.ne', homega]
  <;> ring

theorem morrey_sobolev_coefficient_scale
    (factor meanConstant momentConstant radius bound beta power : ℝ)
    (hmeanConstant : 0 < meanConstant) (hradius : 0 < radius) :
    (2 : ℝ) ^ power *
        (factor ^ power * (bound * radius ^ (1 + beta - power / 2) * momentConstant) +
          (Real.sqrt (meanConstant * radius ^ (-1 : ℝ))) ^ power *
            (bound * radius ^ (1 + beta))) =
      ((2 : ℝ) ^ power *
        (factor ^ power * momentConstant + meanConstant ^ (power / 2))) *
          bound * radius ^ (1 + beta - power / 2) := by
  have hmean : (Real.sqrt (meanConstant * radius ^ (-1 : ℝ))) ^ power *
      (bound * radius ^ (1 + beta)) =
        meanConstant ^ (power / 2) * bound * radius ^ (1 + beta - power / 2) := by
    rw [sqrt_scaled_rpow meanConstant radius power hmeanConstant hradius]
    calc
      _ = meanConstant ^ (power / 2) * bound *
          (radius ^ (-power / 2) * radius ^ (1 + beta)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hradius,
          show -power / 2 + (1 + beta) = 1 + beta - power / 2 by ring]
  rw [hmean]
  ring

theorem morrey_stampacchia_coefficient_scale
    (coefficient bound radius beta power : ℝ)
    (hcoefficient : 0 < coefficient) (hbound : 0 < bound) (hradius : 0 < radius)
    (hpower : 0 < power) :
    (coefficient * bound * radius ^ (1 + beta - power / 2)) ^ (2 / power) *
        (bound * radius ^ (1 + beta)) ^ (1 - 2 / power) =
      coefficient ^ (2 / power) * bound * radius ^ beta := by
  rw [Real.mul_rpow (mul_pos hcoefficient hbound).le (Real.rpow_nonneg hradius.le _),
    Real.mul_rpow hcoefficient.le hbound.le,
    Real.mul_rpow hbound.le (Real.rpow_nonneg hradius.le _),
    ← Real.rpow_mul hradius.le, ← Real.rpow_mul hradius.le]
  calc
    _ = coefficient ^ (2 / power) *
        (bound ^ (2 / power) * bound ^ (1 - 2 / power)) *
        (radius ^ ((1 + beta - power / 2) * (2 / power)) *
          radius ^ ((1 + beta) * (1 - 2 / power))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hbound,
        show 2 / power + (1 - 2 / power) = (1 : ℝ) by ring, Real.rpow_one,
        ← Real.rpow_add hradius,
        show (1 + beta - power / 2) * (2 / power) +
            (1 + beta) * (1 - 2 / power) = beta by
          field_simp [hpower.ne']
          <;> ring]

end

end JSPPenrose
