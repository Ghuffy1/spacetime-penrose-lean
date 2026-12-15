module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.NormNum

/-! A weighted kernel estimate obtained directly from Cauchy--Schwarz and Tonelli. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory
open scoped ENNReal

theorem weighted_kernel_lintegral_sq_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (target : Measure X) (source : Measure Y) [SFinite target] [SFinite source]
    (leftKernel rightKernel : X → Y → ℝ≥0∞) (value : Y → ℝ≥0∞)
    (hleft : Measurable (Function.uncurry leftKernel))
    (hright : Measurable (Function.uncurry rightKernel)) (hvalue : Measurable value)
    (rowBound columnBound : ℝ≥0∞)
    (hrow : ∀ᵐ x ∂target, ∫⁻ y, rightKernel x y ∂source ≤ rowBound)
    (hcolumn : ∀ᵐ y ∂source, ∫⁻ x, leftKernel x y ∂target ≤ columnBound) :
    (∫⁻ x, (∫⁻ y, value y * leftKernel x y ^ (1 / 2 : ℝ) *
        rightKernel x y ^ (1 / 2 : ℝ) ∂source) ^ (2 : ℕ) ∂target) ≤
      rowBound * columnBound * ∫⁻ y, value y ^ (2 : ℕ) ∂source := by
  have hpoint (x : X) (hrowAt : ∫⁻ y, rightKernel x y ∂source ≤ rowBound) :
      (∫⁻ y, value y * leftKernel x y ^ (1 / 2 : ℝ) *
        rightKernel x y ^ (1 / 2 : ℝ) ∂source) ^ (2 : ℕ) ≤
      rowBound * ∫⁻ y, value y ^ (2 : ℕ) * leftKernel x y ∂source := by
    let first := fun y => value y * leftKernel x y ^ (1 / 2 : ℝ)
    let second := fun y => rightKernel x y ^ (1 / 2 : ℝ)
    have hfirst : Measurable first := hvalue.mul (hleft.of_uncurry_left.pow_const _)
    have hsecond : Measurable second := hright.of_uncurry_left.pow_const _
    have hcauchy := ENNReal.lintegral_mul_le_Lp_mul_Lq source
      (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
      hfirst.aemeasurable hsecond.aemeasurable
    have hsquared := pow_le_pow_left₀ zero_le hcauchy 2
    change (∫⁻ y, value y * leftKernel x y ^ (1 / 2 : ℝ) *
        rightKernel x y ^ (1 / 2 : ℝ) ∂source) ^ (2 : ℕ) ≤
      ((∫⁻ y, first y ^ (2 : ℝ) ∂source) ^ (1 / 2 : ℝ) *
        (∫⁻ y, second y ^ (2 : ℝ) ∂source) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) at hsquared
    have hfirstSquare : (fun y => first y ^ (2 : ℝ)) =
        fun y => value y ^ (2 : ℕ) * leftKernel x y := by
      funext y
      dsimp only [first]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
    have hsecondSquare : (fun y => second y ^ (2 : ℝ)) = rightKernel x := by
      funext y
      dsimp only [second]
      rw [← ENNReal.rpow_mul]
      norm_num
    have hrootSquare (number : ℝ≥0∞) : (number ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = number := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    simp only [hfirstSquare, hsecondSquare, mul_pow, hrootSquare] at hsquared
    exact hsquared.trans (by
      rw [mul_comm rowBound]
      exact mul_le_mul_right hrowAt _)
  have hproduct : Measurable (fun pair : X × Y => value pair.2 ^ (2 : ℕ) *
      leftKernel pair.1 pair.2) := ((hvalue.comp measurable_snd).pow_const 2).mul hleft
  calc
    _ ≤ ∫⁻ x, rowBound * ∫⁻ y, value y ^ (2 : ℕ) * leftKernel x y ∂source ∂target := by
      apply lintegral_mono_ae
      filter_upwards [hrow] with x hx
      exact hpoint x hx
    _ = rowBound * ∫⁻ x, ∫⁻ y, value y ^ (2 : ℕ) * leftKernel x y ∂source ∂target :=
      lintegral_const_mul rowBound hproduct.lintegral_prod_right
    _ = rowBound * ∫⁻ y, ∫⁻ x, value y ^ (2 : ℕ) * leftKernel x y ∂target ∂source := by
      rw [lintegral_lintegral_swap hproduct.aemeasurable]
    _ = rowBound * ∫⁻ y, value y ^ (2 : ℕ) *
        (∫⁻ x, leftKernel x y ∂target) ∂source := by
      congr 1
      apply lintegral_congr
      intro y
      exact lintegral_const_mul _ hleft.of_uncurry_right
    _ ≤ rowBound * ∫⁻ y, value y ^ (2 : ℕ) * columnBound ∂source := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hcolumn] with y hy
      exact mul_le_mul_right hy _
    _ = rowBound * columnBound * ∫⁻ y, value y ^ (2 : ℕ) ∂source := by
      rw [lintegral_mul_const _ (hvalue.pow_const 2)]
      ac_rfl

end

end JSPPenrose
