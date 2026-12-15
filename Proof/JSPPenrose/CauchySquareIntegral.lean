module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.NormNum

/-! A squared Cauchy--Schwarz estimate for nonnegative extended-real integrals. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory
open scoped ENNReal

theorem lintegral_sqrt_product_sq_le
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (first second : X → ℝ≥0∞) (hfirst : Measurable first) (hsecond : Measurable second) :
    (∫⁻ point, first point ^ (1 / 2 : ℝ) * second point ^ (1 / 2 : ℝ) ∂measure) ^ (2 : ℕ) ≤
      (∫⁻ point, first point ∂measure) * ∫⁻ point, second point ∂measure := by
  let firstRoot := fun point => first point ^ (1 / 2 : ℝ)
  let secondRoot := fun point => second point ^ (1 / 2 : ℝ)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq measure
    (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
    (hfirst.pow_const (1 / 2 : ℝ)).aemeasurable (hsecond.pow_const (1 / 2 : ℝ)).aemeasurable
  have hsquared := pow_le_pow_left₀ zero_le h 2
  change (∫⁻ point, first point ^ (1 / 2 : ℝ) * second point ^ (1 / 2 : ℝ) ∂measure) ^ (2 : ℕ) ≤
    ((∫⁻ point, firstRoot point ^ (2 : ℝ) ∂measure) ^ (1 / 2 : ℝ) *
      (∫⁻ point, secondRoot point ^ (2 : ℝ) ∂measure) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) at hsquared
  have hsquare (number : ℝ≥0∞) : (number ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = number := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hnatSquare (number : ℝ≥0∞) : (number ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = number := by
    rw [← ENNReal.rpow_two, hsquare]
  simpa only [firstRoot, secondRoot, hsquare, mul_pow, hnatSquare] using hsquared

end

end JSPPenrose
