module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Quantitative gaps for the two signed exponentials on a bounded value interval. -/

@[expose] public section

namespace JSPPenrose

theorem exponential_gap_bounds (rate bound lower upper : ℝ)
    (hrate : 0 ≤ rate) (hlower : -bound ≤ lower) (horder : lower ≤ upper)
    (hupper : upper ≤ bound) :
    rate * Real.exp (-rate * bound) * (upper - lower) ≤
        Real.exp (rate * upper) - Real.exp (rate * lower) ∧
      Real.exp (rate * upper) - Real.exp (rate * lower) ≤
        rate * Real.exp (rate * bound) * (upper - lower) := by
  have hgap : 0 ≤ rate * (upper - lower) := mul_nonneg hrate (sub_nonneg.mpr horder)
  have hforward := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (rate * (upper - lower)))
    (Real.exp_pos (rate * lower)).le
  have hforwardProduct : Real.exp (rate * lower) * Real.exp (rate * (upper - lower)) =
      Real.exp (rate * upper) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hforwardProduct] at hforward
  have hbackward := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (rate * (lower - upper)))
    (Real.exp_pos (rate * upper)).le
  have hbackwardProduct : Real.exp (rate * upper) * Real.exp (rate * (lower - upper)) =
      Real.exp (rate * lower) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hbackwardProduct] at hbackward
  have hlowerExp : Real.exp (-rate * bound) ≤ Real.exp (rate * lower) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlower hrate]
  have hupperExp : Real.exp (rate * upper) ≤ Real.exp (rate * bound) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hupper hrate)
  have hlowerProduct := mul_le_mul_of_nonneg_right hlowerExp hgap
  have hupperProduct := mul_le_mul_of_nonneg_right hupperExp hgap
  constructor <;> nlinarith only [hforward, hbackward, hlowerProduct, hupperProduct]

theorem signed_exponential_midpoint_gaps (rate bound lower upper : ℝ)
    (hrate : 0 < rate) (hlower : -bound ≤ lower) (horder : lower ≤ upper)
    (hupper : upper ≤ bound) :
    rate * Real.exp (-rate * bound) * (upper - lower) / 2 ≤
        Real.exp (rate * upper) - Real.exp (rate * ((upper + lower) / 2)) ∧
      rate * Real.exp (-rate * bound) * (upper - lower) / 2 ≤
        Real.exp (-rate * lower) - Real.exp (-rate * ((upper + lower) / 2)) := by
  have hmidLower : -bound ≤ (upper + lower) / 2 := by linarith
  have hmidUpper : (upper + lower) / 2 ≤ upper := by linarith
  have hnegativeLower : -bound ≤ -(upper + lower) / 2 := by linarith
  have hnegativeOrder : -(upper + lower) / 2 ≤ -lower := by linarith
  have hnegativeUpper : -lower ≤ bound := by linarith
  have hfirst := (exponential_gap_bounds rate bound ((upper + lower) / 2) upper
    hrate.le hmidLower hmidUpper hupper).1
  have hsecond := (exponential_gap_bounds rate bound (-(upper + lower) / 2) (-lower)
    hrate.le hnegativeLower hnegativeOrder hnegativeUpper).1
  constructor
  · nlinarith only [hfirst]
  · have hexponent : rate * (-(upper + lower) / 2) = -rate * ((upper + lower) / 2) := by ring
    rw [hexponent, show rate * -lower = -rate * lower by ring] at hsecond
    nlinarith only [hsecond]

theorem exponential_gap_implies_value_gap (rate bound lower upper gap : ℝ)
    (hrate : 0 < rate) (hlower : -bound ≤ lower) (horder : lower ≤ upper)
    (hupper : upper ≤ bound)
    (hgap : gap ≤ Real.exp (rate * upper) - Real.exp (rate * lower)) :
    gap / (rate * Real.exp (rate * bound)) ≤ upper - lower := by
  have hdenominator : 0 < rate * Real.exp (rate * bound) := mul_pos hrate (Real.exp_pos _)
  apply (div_le_iff₀ hdenominator).mpr
  nlinarith only [hgap, (exponential_gap_bounds rate bound lower upper hrate.le hlower horder hupper).2]

end JSPPenrose
