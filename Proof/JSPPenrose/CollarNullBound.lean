module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The elementary lower bound turning the collar operator and small horizontal
factor estimates into a positive null-energy margin.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

theorem null_energy_lower_bound_of_small_factor
    (factor laplacian operatorRatio gap : ℝ) (hgap : 0 < gap)
    (hfactor : |factor| ≤ 1 / 6) (hlaplacian : |laplacian| ≤ gap / 4)
    (hoperator : gap ≤ operatorRatio) :
    gap / 2 ≤ Real.exp (-(2 * factor)) * (operatorRatio - laplacian) := by
  have hfactorUpper : factor ≤ 1 / 6 := (le_abs_self factor).trans hfactor
  have hexponential : (2 : ℝ) / 3 ≤ Real.exp (-(2 * factor)) := by
    have hlinear := Real.add_one_le_exp (-(2 * factor))
    linarith only [hfactorUpper, hlinear]
  have hlaplacianUpper : laplacian ≤ gap / 4 := (le_abs_self laplacian).trans hlaplacian
  have hbracket : 3 * gap / 4 ≤ operatorRatio - laplacian := by
    linarith only [hoperator, hlaplacianUpper]
  have hpositive : 0 ≤ 3 * gap / 4 := by positivity
  have hfirst := mul_le_mul_of_nonneg_right hexponential hpositive
  have hsecond := mul_le_mul_of_nonneg_left hbracket (Real.exp_nonneg (-(2 * factor)))
  nlinarith only [hfirst, hsecond]

theorem conformal_factor_lower_bound_of_small_factor
    (factor tolerance : ℝ) (htolerance : 0 < tolerance)
    (hfactor : |factor| ≤ Real.log (1 + tolerance)) :
    (1 + tolerance)⁻¹ ^ 2 ≤ Real.exp (2 * factor) := by
  have hpositive : 0 < 1 + tolerance := by linarith
  have hlower : -Real.log (1 + tolerance) ≤ factor := by
    have h := neg_abs_le factor
    linarith only [h, hfactor]
  have hexponential := Real.exp_le_exp.mpr (show -(2 * Real.log (1 + tolerance)) ≤
      2 * factor by linarith only [hlower])
  have hidentity : Real.exp (-(2 * Real.log (1 + tolerance))) = (1 + tolerance)⁻¹ ^ 2 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hpositive]
    simp only [mul_inv_rev, pow_two]
  rwa [hidentity] at hexponential

end JSPPenrose.CollarConstraint
