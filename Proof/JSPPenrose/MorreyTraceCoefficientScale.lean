module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Exact radius dependence of the two coefficients in the local Morrey trace estimate. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose

noncomputable section

open MeasureTheory Metric

theorem morrey_trace_coefficient_scale
    (center : EuclideanSpace ℝ (Fin 3)) (radius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hepsilon : 0 < epsilon) (hgap : epsilon < beta) :
    2 * (((2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))) ^ (2 : ℕ)) *
        (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) * (2 * radius) ^ epsilon) /
          (1 - (1 / 2 : ℝ) ^ epsilon)) *
        (((2 : ℝ) ^ (1 + epsilon) * bound * (2 * radius) ^ (beta - epsilon)) /
          (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) =
      (2048 * (2 : ℝ) ^ beta /
        (9 * (Real.pi * 4 / 3) * (1 - (1 / 2 : ℝ) ^ epsilon) *
          (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))) * bound * radius ^ beta ∧
    2 * (bound * radius ^ (1 + beta) / volume.real (ball center radius)) * (2 * radius ^ (2 : ℕ)) =
      (4 / (Real.pi * 4 / 3)) * bound * radius ^ beta := by
  let omega := Real.pi * 4 / 3
  have homega : omega ≠ 0 := by dsimp only [omega]; positivity
  have hfirstDenominator : 1 - (1 / 2 : ℝ) ^ epsilon ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hepsilon)).ne'
  have hsecondDenominator : 1 - (1 / 2 : ℝ) ^ (beta - epsilon) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap))).ne'
  have hvolume : volume.real (ball center radius) = omega * radius ^ (3 : ℕ) := by
    simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    dsimp only [omega]
    ring
  have hfactor : (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius)) =
      8 / (3 * omega) := by
    rw [hvolume]
    field_simp [hradius.ne', homega]
    <;> ring
  have htwoPowers : (2 : ℝ) ^ (3 - epsilon) * (2 : ℝ) ^ (1 + epsilon) = 16 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (3 - epsilon) + (1 + epsilon) = (4 : ℝ) by ring]
    change (2:ℝ) ^ ((4:ℕ):ℝ) = 16
    rw [Real.rpow_natCast]
    norm_num
  have hradiusPowers : (2 * radius) ^ epsilon * (2 * radius) ^ (beta - epsilon) =
      (2 : ℝ) ^ beta * radius ^ beta := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * radius),
      show epsilon + (beta - epsilon) = beta by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hradius.le]
  have hfirstNumerator :
      ((2 : ℝ) ^ (3 - epsilon) * omega * (2 * radius) ^ epsilon) *
        ((2 : ℝ) ^ (1 + epsilon) * bound * (2 * radius) ^ (beta - epsilon)) =
      16 * omega * bound * ((2 : ℝ) ^ beta * radius ^ beta) := by
    calc
      _ = ((2 : ℝ) ^ (3 - epsilon) * (2 : ℝ) ^ (1 + epsilon)) * omega * bound *
          ((2 * radius) ^ epsilon * (2 * radius) ^ (beta - epsilon)) := by ring
      _ = _ := by rw [htwoPowers, hradiusPowers]
  constructor
  · change 2 * (_ ^ (2 : ℕ)) * (_ / _) * (_ / _) = _
    rw [hfactor]
    change 2 * ((8 / (3 * omega)) ^ (2 : ℕ)) *
        (((2 : ℝ) ^ (3 - epsilon) * omega * (2 * radius) ^ epsilon) / _) * (_ / _) = _
    have E (A B C D T : ℝ) : T * (A/B) * (C/D) = T * (A*C)/(B*D) := by ring
    rw [E, hfirstNumerator]
    change 2 * (8 / (3 * omega)) ^ (2 : ℕ) * (16 * omega * bound * ((2:ℝ)^beta * radius^beta)) / _ =
      (2048 * (2 : ℝ)^beta / (9 * omega * (1 - (1/2:ℝ)^epsilon) * (1 - (1/2:ℝ)^(beta-epsilon)))) * bound * radius^beta
    field_simp [homega, hfirstDenominator, hsecondDenominator]
    <;> ring
  · rw [hvolume, Real.rpow_add hradius, Real.rpow_one]
    change 2 * (bound * (radius * radius ^ beta) / (omega * radius ^ (3 : ℕ))) *
      (2 * radius ^ (2 : ℕ)) = (4 / omega) * bound * radius ^ beta
    field_simp [hradius.ne', homega]
    <;> ring

end

end JSPPenrose
