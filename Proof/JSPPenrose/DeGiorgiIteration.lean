module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Superlinear iteration used in the measurable-coefficient De Giorgi
level-set argument. The threshold is explicit in the growth factor
and superlinear exponent.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter
open scoped Topology

theorem geometric_superlinear_iteration
    {value : ℕ → ℝ} {constant growth exponent : ℝ}
    (hvalue : ∀ index, 0 ≤ value index) (hconstant : 0 < constant)
    (hgrowth : 1 < growth) (hexponent : 0 < exponent)
    (hstep : ∀ index, value (index + 1) ≤
      constant * growth ^ index * value index ^ (1 + exponent))
    (hinitial : value 0 ≤ constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2)) :
    (∀ index, value index ≤ constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2) *
      growth ^ (-(index : ℝ) / exponent)) ∧ Tendsto value atTop (𝓝 0) := by
  let threshold := constant ^ (-1 / exponent) * growth ^ (-1 / exponent ^ 2)
  have hthreshold : 0 < threshold := mul_pos (Real.rpow_pos_of_pos hconstant _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hgrowth) _)
  have hthresholdPower : threshold ^ exponent = constant⁻¹ * growth ^ (-1 / exponent) := by
    dsimp only [threshold]
    rw [Real.mul_rpow (Real.rpow_nonneg hconstant.le _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hconstant.le, ← Real.rpow_mul (zero_lt_one.trans hgrowth).le]
    have hfirst : (-1 / exponent) * exponent = -1 := by field_simp [hexponent.ne']
    have hsecond : (-1 / exponent ^ 2) * exponent = -1 / exponent := by
      field_simp [hexponent.ne']
      <;> ring
    rw [hfirst, hsecond, Real.rpow_neg_one]
  have hbalance : constant * threshold ^ exponent = growth ^ (-1 / exponent) := by
    rw [hthresholdPower, ← mul_assoc, mul_inv_cancel₀ hconstant.ne', one_mul]
  have hgeometric : ∀ index, value index ≤ threshold * growth ^ (-(index : ℝ) / exponent) := by
    intro index
    induction index with
    | zero => simpa only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] using hinitial
    | succ index hinduction =>
      have hpower := Real.rpow_le_rpow (hvalue index) hinduction (by positivity : 0 ≤ 1 + exponent)
      have hfactor : 0 ≤ constant * growth ^ index := by positivity
      have hnext := (hstep index).trans (mul_le_mul_of_nonneg_left hpower hfactor)
      have hproduct : (threshold * growth ^ (-(index : ℝ) / exponent)) ^ (1 + exponent) =
          threshold * threshold ^ exponent * growth ^ ((-(index : ℝ) / exponent) * (1 + exponent)) := by
        rw [Real.mul_rpow hthreshold.le (Real.rpow_nonneg (zero_lt_one.trans hgrowth).le _),
          ← Real.rpow_mul (zero_lt_one.trans hgrowth).le, Real.rpow_add hthreshold,
          Real.rpow_one]
      rw [hproduct] at hnext
      have hclosed : constant * growth ^ index *
          (threshold * threshold ^ exponent * growth ^ ((-(index : ℝ) / exponent) * (1 + exponent))) =
          threshold * growth ^ (-((index + 1 : ℕ) : ℝ) / exponent) := by
        calc
          _ = threshold * (constant * threshold ^ exponent) *
              (growth ^ (index : ℝ) * growth ^ ((-(index : ℝ) / exponent) * (1 + exponent))) := by
            rw [Real.rpow_natCast]
            ring
          _ = threshold * (growth ^ (-1 / exponent) *
              (growth ^ (index : ℝ) * growth ^ ((-(index : ℝ) / exponent) * (1 + exponent)))) := by
            rw [hbalance]
            ring
          _ = threshold * growth ^ (-((index + 1 : ℕ) : ℝ) / exponent) := by
            rw [← Real.rpow_add (zero_lt_one.trans hgrowth), ← Real.rpow_add (zero_lt_one.trans hgrowth)]
            congr 2
            push_cast
            field_simp [hexponent.ne']
            <;> ring
      exact hnext.trans_eq hclosed
  refine ⟨hgeometric, ?_⟩
  let ratio := growth ^ (-1 / exponent)
  have hratioNonnegative : 0 ≤ ratio := Real.rpow_nonneg (zero_lt_one.trans hgrowth).le _
  have hratioLessOne : ratio < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg hgrowth
    exact div_neg_of_neg_of_pos (by norm_num) hexponent
  have hlimit := (tendsto_pow_atTop_nhds_zero_of_lt_one hratioNonnegative hratioLessOne).const_mul threshold
  have hlimit' : Tendsto (fun index : ℕ => threshold * growth ^ (-(index : ℝ) / exponent))
      atTop (𝓝 0) := by
    convert hlimit using 1
    · funext index
      dsimp only [ratio]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hgrowth).le]
      congr 2
      ring
    · ring
  exact squeeze_zero hvalue hgeometric hlimit'

end

end JSPPenrose.DeGiorgi
