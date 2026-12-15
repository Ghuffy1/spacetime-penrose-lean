module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Local strong monotonicity gives an unrestricted inequality with a norm-excess penalty. -/

@[expose] public section

namespace JSPPenrose

open scoped RealInnerProductSpace

theorem strongly_monotone_on_ball_with_excess
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (flux : V → V) (bound coercivity : ℝ)
    (hbound : 0 ≤ bound) (hcoercivity : 0 ≤ coercivity)
    (hmonotone : ∀ first second, 0 ≤ inner ℝ (flux first - flux second) (first - second))
    (hlocal : ∀ first second, ‖first‖ ≤ bound + 1 → ‖second‖ ≤ bound + 1 →
      coercivity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux first - flux second) (first - second))
    (first second : V) :
    coercivity * ‖first - second‖ ^ 2 ≤
      inner ℝ (flux first - flux second) (first - second) +
        (2 * coercivity * (2 * bound + 1) ^ 2) *
          ((max (‖first‖ - bound) 0) ^ 2 + (max (‖second‖ - bound) 0) ^ 2) := by
  let firstExcess := max (‖first‖ - bound) 0
  let secondExcess := max (‖second‖ - bound) 0
  have hfirstNonnegative : 0 ≤ firstExcess := le_max_right _ _
  have hsecondNonnegative : 0 ≤ secondExcess := le_max_right _ _
  have hpenalty : 0 ≤ (2 * coercivity * (2 * bound + 1) ^ 2) *
      (firstExcess ^ 2 + secondExcess ^ 2) := by positivity
  change coercivity * ‖first - second‖ ^ 2 ≤
    inner ℝ (flux first - flux second) (first - second) +
      (2 * coercivity * (2 * bound + 1) ^ 2) * (firstExcess ^ 2 + secondExcess ^ 2)
  by_cases hbounded : ‖first‖ ≤ bound + 1 ∧ ‖second‖ ≤ bound + 1
  · exact (hlocal first second hbounded.1 hbounded.2).trans (le_add_of_nonneg_right hpenalty)
  have hfirstNorm : ‖first‖ ≤ bound + firstExcess := by
    dsimp only [firstExcess]
    linarith only [le_max_left (‖first‖ - bound) 0]
  have hsecondNorm : ‖second‖ ≤ bound + secondExcess := by
    dsimp only [secondExcess]
    linarith only [le_max_left (‖second‖ - bound) 0]
  have hsum : 1 ≤ firstExcess + secondExcess := by
    by_contra hfailure
    have hsmall : firstExcess + secondExcess < 1 := lt_of_not_ge hfailure
    apply hbounded
    constructor <;> linarith only [hfirstNorm, hsecondNorm, hfirstNonnegative,
      hsecondNonnegative, hsmall]
  have hfactor : 0 ≤ 2 * bound + 1 := by linarith only [hbound]
  have hdifference : ‖first - second‖ ≤ (2 * bound + 1) * (firstExcess + secondExcess) := by
    have hscale := mul_nonneg hbound (sub_nonneg.mpr hsum)
    have htriangle := norm_sub_le first second
    nlinarith only [hfirstNorm, hsecondNorm, htriangle, hscale]
  have hsquare : ‖first - second‖ ^ 2 ≤
      ((2 * bound + 1) * (firstExcess + secondExcess)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfactor
      (add_nonneg hfirstNonnegative hsecondNonnegative))).mpr hdifference
  have hexcessSquare : (firstExcess + secondExcess) ^ 2 ≤
      2 * (firstExcess ^ 2 + secondExcess ^ 2) := by
    nlinarith only [sq_nonneg (firstExcess - secondExcess)]
  have hscaled := mul_le_mul_of_nonneg_left hexcessSquare
    (mul_nonneg hcoercivity (sq_nonneg (2 * bound + 1)))
  calc
    coercivity * ‖first - second‖ ^ 2 ≤
        coercivity * (((2 * bound + 1) * (firstExcess + secondExcess)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsquare hcoercivity
    _ ≤ (2 * coercivity * (2 * bound + 1) ^ 2) *
        (firstExcess ^ 2 + secondExcess ^ 2) := by nlinarith only [hscaled]
    _ ≤ _ := le_add_of_nonneg_left (hmonotone first second)

end JSPPenrose
