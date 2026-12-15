import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Convert

/-! Algebraic coefficients for a weighted maximum principle on three-dimensional graphs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def tilt (b : ℝ) : ℝ := 3 * (1 - b) ^ 2

def traceCoeff (b : ℝ) : ℝ := (1 + tilt b) / (3 + 2 * tilt b)

theorem tilt_nonneg (b : ℝ) : 0 ≤ tilt b := by unfold tilt; positivity

private theorem coeff_0 {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    1 / 70 + (3 / 7 : ℝ) * (1 - b / 2) ≤
      traceCoeff b := by
  have hz := sub_nonneg.mpr hu
  have hp : 0 < 3 + 2 * tilt b := by unfold tilt; positivity
  have hid : (3 + 2 * tilt b) * traceCoeff b = 1 + tilt b := by
    unfold traceCoeff
    exact mul_div_cancel₀ _ hp.ne'
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sub_nonneg]
  convert_to 0 ≤
      (1/70) * (1 - b) ^ 3 +
      (9/7) * b * (1 - b) ^ 2 +
      (3/10) * b ^ 2 * (1 - b) +
      (11/35) * b ^ 3 using 1
  · unfold tilt at hid ⊢
    linear_combination hid
  · positivity

private theorem coeff_1 {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    1 / 6 + b * (1 + b) / 2 * (1 + tilt b) ≤
      (1 + b)^2 * traceCoeff b := by
  have hz := sub_nonneg.mpr hu
  have hp : 0 < 3 + 2 * tilt b := by unfold tilt; positivity
  have hid : (3 + 2 * tilt b) * traceCoeff b = 1 + tilt b := by
    unfold traceCoeff
    exact mul_div_cancel₀ _ hp.ne'
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sub_nonneg]
  convert_to 0 ≤
      (5/2) * (1 - b) ^ 10 +
      (11) * b * (1 - b) ^ 9 +
      (27/2) * b ^ 2 * (1 - b) ^ 8 +
      (3/2) * b ^ 3 * (1 - b) ^ 7 +
      (9) * b ^ 4 * (1 - b) ^ 6 +
      (99/2) * b ^ 5 * (1 - b) ^ 5 +
      (72) * b ^ 6 * (1 - b) ^ 4 +
      (105/2) * b ^ 7 * (1 - b) ^ 3 +
      (45/2) * b ^ 8 * (1 - b) ^ 2 +
      (11/2) * b ^ 9 * (1 - b) +
      (1/2) * b ^ 10 using 1
  · unfold tilt at hid ⊢
    linear_combination (1 + b)^2 * hid
  · positivity

private theorem coeff_2 {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    -1 / 12 + 1 / 2 + 7 / 5 * (1 - 3 / 7 * (1 - b))^2 - b / 2 * (1 - 3 / 7 * (1 - b)) ≤
      2 * (1 + b) * traceCoeff b := by
  have hz := sub_nonneg.mpr hu
  have hp : 0 < 3 + 2 * tilt b := by unfold tilt; positivity
  have hid : (3 + 2 * tilt b) * traceCoeff b = 1 + tilt b := by
    unfold traceCoeff
    exact mul_div_cancel₀ _ hp.ne'
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sub_nonneg]
  convert_to 0 ≤
      (19/140) * (1 - b) ^ 11 +
      (613/140) * b * (1 - b) ^ 10 +
      (4129/140) * b ^ 2 * (1 - b) ^ 9 +
      (13287/140) * b ^ 3 * (1 - b) ^ 8 +
      (1779/10) * b ^ 4 * (1 - b) ^ 7 +
      (417/2) * b ^ 5 * (1 - b) ^ 6 +
      (309/2) * b ^ 6 * (1 - b) ^ 5 +
      (4857/70) * b ^ 7 * (1 - b) ^ 4 +
      (2307/140) * b ^ 8 * (1 - b) ^ 3 +
      (181/140) * b ^ 9 * (1 - b) ^ 2 +
      (1/140) * b ^ 10 * (1 - b) +
      (1/20) * b ^ 11 using 1
  · unfold tilt at hid ⊢
    linear_combination (2 * (1 + b)) * hid
  · positivity

/-- Positive definiteness of the limiting quadratic in the cylindrical regime. -/
theorem cylinder_positive {s q b : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hu : b ≤ 1) :
    (s + q)^2 / 1000 ≤
      traceCoeff b * (s + (1 + b) * q)^2 -
        (3 / 7) * (1 - b / 2) * s^2 -
        b * (1 + b) / 2 * (1 + tilt b) * q^2 -
        (1 / 2 + 7 / 5 * (1 - 3 / 7 * (1 - b))^2 -
          b / 2 * (1 - 3 / 7 * (1 - b))) * s * q := by
  have h0 := mul_le_mul_of_nonneg_right (coeff_0 hb hu) (sq_nonneg s)
  have h1 := mul_le_mul_of_nonneg_right (coeff_1 hb hu) (sq_nonneg q)
  have h2 := mul_le_mul_of_nonneg_right (coeff_2 hb hu) (mul_nonneg hs hq)
  linarith only [h0,h1,h2,sq_nonneg (2 * s - 7 * q),sq_nonneg s,sq_nonneg q,mul_nonneg hs hq]

/-- When b tends to 1 the stronger cylindrical Ricci bound is unnecessary. -/
theorem general_positive (s q : ℝ) :
    (s + q)^2 / 1000 ≤
      traceCoeff 1 * (s + (1 + 1) * q)^2 -
        (3 / 7) * (1 - 1 / 2) * s^2 -
        1 * (1 + 1) / 2 * (1 + tilt 1) * q^2 -
        (2 / 3 + 7 / 5 * (1 - 3 / 7 * (1 - 1))^2 -
          1 / 2 * (1 - 3 / 7 * (1 - 1))) * s * q := by
  unfold traceCoeff tilt
  linarith only [sq_nonneg (2 * s - 3 * q),sq_nonneg s,sq_nonneg q]

end JSPPenrose.AMOuter.Curvature
