module

public import JSPPenrose.DeGiorgiIteration

/-!
Small-data iteration when the nonlinear recurrence is available only
below a fixed energy threshold. The threshold condition is propagated.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter
open scoped Topology

theorem conditional_geometric_superlinear_iteration
    {value : ℕ → ℝ} {constant growth exponent : ℝ}
    (hvalue : ∀ index, 0 ≤ value index) (hconstant : 0 < constant)
    (hgrowth : 1 < growth) (hexponent : 0 < exponent)
    (hthreshold : constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2) ≤ 1)
    (hinitial : value 0 ≤ constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2))
    (hstep : ∀ index, value index ≤ 1 → value (index + 1) ≤
      constant * growth ^ index * value index ^ (1 + exponent)) :
    (∀ index, value index ≤ constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2) *
      growth ^ (-(index : ℝ) / exponent)) ∧ Tendsto value atTop (𝓝 0) := by
  let threshold := constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2)
  have hthresholdNonnegative : 0 ≤ threshold := by dsimp only [threshold]; positivity
  have hpowerLeOne (index : ℕ) : growth ^ (-(index : ℝ) / exponent) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hgrowth.le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg index)) hexponent.le)
  have hbounded : ∀ index, value index ≤ threshold * growth ^ (-(index : ℝ) / exponent) := by
    intro index
    induction index using Nat.strong_induction_on with
    | ind index hinduction =>
      let stopped : ℕ → ℝ := fun count => if count ≤ index then value count else 0
      have hstoppedNonnegative : ∀ count, 0 ≤ stopped count := by
        intro count
        dsimp only [stopped]
        split_ifs
        · exact hvalue count
        · exact le_rfl
      have hstoppedInitial : stopped 0 ≤ threshold := by
        simpa only [stopped, Nat.zero_le, ↓reduceIte] using hinitial
      have hstoppedStep : ∀ count, stopped (count + 1) ≤
          constant * growth ^ count * stopped count ^ (1 + exponent) := by
        intro count
        by_cases hnext : count + 1 ≤ index
        · have hcount : count ≤ index := (Nat.le_succ count).trans hnext
          have hcountLess : count < index := Nat.lt_of_succ_le hnext
          have hsmall : value count ≤ 1 :=
            (hinduction count hcountLess).trans
              ((mul_le_mul_of_nonneg_left (hpowerLeOne count) hthresholdNonnegative).trans
                (by simpa only [mul_one] using hthreshold))
          simpa only [stopped, if_pos hnext, if_pos hcount] using hstep count hsmall
        · have hzero : stopped (count + 1) = 0 := if_neg hnext
          rw [hzero]
          exact mul_nonneg (mul_nonneg hconstant.le
            (pow_nonneg (zero_lt_one.trans hgrowth).le _))
            (Real.rpow_nonneg (hstoppedNonnegative count) _)
      have hresult := geometric_superlinear_iteration hstoppedNonnegative hconstant hgrowth
        hexponent hstoppedStep hstoppedInitial
      simpa only [stopped, le_refl, ↓reduceIte] using hresult.1 index
  have hglobalStep : ∀ index, value (index + 1) ≤
      constant * growth ^ index * value index ^ (1 + exponent) := by
    intro index
    apply hstep index
    exact (hbounded index).trans
      ((mul_le_mul_of_nonneg_left (hpowerLeOne index) hthresholdNonnegative).trans
        (by simpa only [mul_one] using hthreshold))
  exact geometric_superlinear_iteration hvalue hconstant hgrowth hexponent hglobalStep hinitial

theorem level_recurrence_below_one
    {energy result constant forcingNorm gradientBound firstGap secondGap : ℝ}
    (henergy : 0 ≤ energy) (hsmall : energy ≤ 1)
    (hconstant : 0 ≤ constant) (hforcing : 0 ≤ forcingNorm) (hforcingSmall : forcingNorm ≤ 1)
    (hgradient : 0 ≤ gradientBound)
    (hfirst : 0 < firstGap) (hfirstSmall : firstGap ≤ 1)
    (hsecond : 0 < secondGap) (hsecondSmall : secondGap ≤ 1)
    (hresult : result ≤ constant *
      (gradientBound ^ 2 / (secondGap ^ 2) ^ (2 / 3 : ℝ) * energy ^ (5 / 3 : ℝ) +
        forcingNorm ^ 2 /
          ((firstGap ^ 2) ^ (2 / 3 : ℝ) * (secondGap ^ 2) ^ (2 / 3 : ℝ)) *
            energy ^ (4 / 3 : ℝ))) :
    result ≤ constant *
      (gradientBound ^ 2 / secondGap ^ 2 + 1 / (firstGap ^ 2 * secondGap ^ 2)) *
        energy ^ (4 / 3 : ℝ) := by
  have hfirstSquare : firstGap ^ 2 ≤ 1 := by nlinarith
  have hsecondSquare : secondGap ^ 2 ≤ 1 := by nlinarith
  have hfirstPower := Real.self_le_rpow_of_le_one (sq_nonneg firstGap) hfirstSquare
    (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hsecondPower := Real.self_le_rpow_of_le_one (sq_nonneg secondGap) hsecondSquare
    (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hfirstPositive : 0 < firstGap ^ 2 := sq_pos_of_pos hfirst
  have hsecondPositive : 0 < secondGap ^ 2 := sq_pos_of_pos hsecond
  have hgradientTerm : gradientBound ^ 2 / (secondGap ^ 2) ^ (2 / 3 : ℝ) ≤
      gradientBound ^ 2 / secondGap ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hsecondPositive hsecondPower
  have hforcingSquare : forcingNorm ^ 2 ≤ 1 := by nlinarith
  have hdenominators : firstGap ^ 2 * secondGap ^ 2 ≤
      (firstGap ^ 2) ^ (2 / 3 : ℝ) * (secondGap ^ 2) ^ (2 / 3 : ℝ) :=
    mul_le_mul hfirstPower hsecondPower (sq_nonneg secondGap) (by positivity)
  have hforcingTerm : forcingNorm ^ 2 /
        ((firstGap ^ 2) ^ (2 / 3 : ℝ) * (secondGap ^ 2) ^ (2 / 3 : ℝ)) ≤
      1 / (firstGap ^ 2 * secondGap ^ 2) := by
    exact (div_le_div_of_nonneg_right hforcingSquare (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (mul_pos hfirstPositive hsecondPositive) hdenominators)
  have henergyPower : energy ^ (5 / 3 : ℝ) ≤ energy ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' henergy hsmall (by norm_num) (by norm_num)
  refine hresult.trans ?_
  calc
    _ ≤ constant *
        (gradientBound ^ 2 / secondGap ^ 2 * energy ^ (4 / 3 : ℝ) +
          (1 / (firstGap ^ 2 * secondGap ^ 2)) * energy ^ (4 / 3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hconstant
      exact add_le_add
        (mul_le_mul hgradientTerm henergyPower (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hforcingTerm (by positivity))
    _ = _ := by ring

end

end JSPPenrose.DeGiorgi
