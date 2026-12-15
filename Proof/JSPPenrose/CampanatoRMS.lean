module

public import JSPPenrose.CampanatoIteration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
Passing from squared mean oscillation estimates to the nonnegative
oscillation recurrence used in the coupled Campanato iteration.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CampanatoIteration

noncomputable section

theorem error_le_of_squared_recurrence
    {nextError error mean sourceBound driftBound contraction perturbation weight : ℝ}
    (hnextError : 0 ≤ nextError) (herror : 0 ≤ error) (hmean : 0 ≤ mean)
    (hsourceBound : 0 ≤ sourceBound) (hdriftBound : 0 ≤ driftBound)
    (hcontraction : 0 ≤ contraction) (hperturbation : 0 ≤ perturbation)
    (hweight : 0 ≤ weight)
    (hsquared : nextError ^ 2 ≤ contraction ^ 2 * error ^ 2 +
      perturbation ^ 2 * weight ^ 2 *
        (sourceBound ^ 2 + driftBound ^ 2 * (mean ^ 2 + error ^ 2))) :
    nextError ≤ contraction * error + perturbation * weight *
      (sourceBound + driftBound * (mean + error)) := by
  have hmeanError : 0 ≤ mean + error := add_nonneg hmean herror
  have hsource : 0 ≤ sourceBound + driftBound * (mean + error) :=
    add_nonneg hsourceBound (mul_nonneg hdriftBound hmeanError)
  have hquadratic : sourceBound ^ 2 + driftBound ^ 2 * (mean ^ 2 + error ^ 2) ≤
      (sourceBound + driftBound * (mean + error)) ^ 2 := by
    nlinarith [mul_nonneg hmean herror,
      mul_nonneg (sq_nonneg driftBound) (mul_nonneg hmean herror),
      mul_nonneg hsourceBound (mul_nonneg hdriftBound hmeanError)]
  have hweighted := mul_le_mul_of_nonneg_left hquadratic
    (mul_nonneg (sq_nonneg perturbation) (sq_nonneg weight))
  have hcross : 0 ≤ (contraction * error) *
      (perturbation * weight * (sourceBound + driftBound * (mean + error))) :=
    mul_nonneg (mul_nonneg hcontraction herror)
      (mul_nonneg (mul_nonneg hperturbation hweight) hsource)
  apply (sq_le_sq₀ hnextError (add_nonneg (mul_nonneg hcontraction herror)
    (mul_nonneg (mul_nonneg hperturbation hweight) hsource))).mp
  nlinarith [hsquared, hweighted]

theorem error_le_of_normalized_squared_recurrence
    {nextError error mean sourceBound driftBound comparison radius exponent : ℝ}
    (hnextError : 0 ≤ nextError) (herror : 0 ≤ error) (hmean : 0 ≤ mean)
    (hsourceBound : 0 ≤ sourceBound) (hdriftBound : 0 ≤ driftBound)
    (hcomparison : 0 ≤ comparison) (hradius : 0 < radius)
    (hsquared : nextError ^ 2 ≤ (1 / 4 : ℝ) * error ^ 2 +
      comparison * radius ^ (2 * exponent) *
        (2 * sourceBound ^ 2 + 18 * driftBound ^ 2 * (mean ^ 2 + error ^ 2))) :
    nextError ≤ (1 / 2 : ℝ) * error + Real.sqrt (18 * comparison) * radius ^ exponent *
      (sourceBound + driftBound * (mean + error)) := by
  have hweight : 0 ≤ radius ^ exponent := Real.rpow_nonneg hradius.le exponent
  have hscaledRadius : radius ^ (2 * exponent) = (radius ^ exponent) ^ 2 := by
    rw [mul_comm (2 : ℝ) exponent]
    exact Real.rpow_mul_natCast hradius.le exponent 2
  have hconstant : Real.sqrt (18 * comparison) ^ 2 = 18 * comparison :=
    Real.sq_sqrt (by positivity)
  have hsourceSquares : 0 ≤ sourceBound ^ 2 := sq_nonneg sourceBound
  have hnormalized : nextError ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * error ^ 2 +
      Real.sqrt (18 * comparison) ^ 2 * (radius ^ exponent) ^ 2 *
        (sourceBound ^ 2 + driftBound ^ 2 * (mean ^ 2 + error ^ 2)) := by
    rw [hscaledRadius] at hsquared
    rw [hconstant]
    have hextra : 0 ≤ comparison * (radius ^ exponent) ^ 2 * sourceBound ^ 2 :=
      mul_nonneg (mul_nonneg hcomparison (sq_nonneg _)) hsourceSquares
    nlinarith [hsquared]
  exact error_le_of_squared_recurrence hnextError herror hmean hsourceBound hdriftBound
    (by norm_num) (Real.sqrt_nonneg _) hweight hnormalized

end

end JSPPenrose.CampanatoIteration
