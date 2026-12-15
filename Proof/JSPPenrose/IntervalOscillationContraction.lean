module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! An endpoint improvement above an error threshold gives a nested interval contraction. -/

@[expose] public section

namespace JSPPenrose

open MeasureTheory Filter

theorem interval_contraction_of_large_width_improvement
    {X : Type*} [MeasurableSpace X] (measure : Measure X) (value : X → ℝ)
    (lower upper gain errorConstant error : ℝ)
    (horder : lower ≤ upper) (hgain : 0 < gain) (hgainSmall : gain < 1)
    (hconstant : 0 < errorConstant) (herror : 0 ≤ error)
    (hrange : ∀ᵐ point ∂measure, lower ≤ value point ∧ value point ≤ upper)
    (himprovement : 0 < upper - lower → errorConstant * error ≤ upper - lower →
      (∀ᵐ point ∂measure, value point ≤ upper - gain * (upper - lower)) ∨
        (∀ᵐ point ∂measure, lower + gain * (upper - lower) ≤ value point)) :
    ∃ newLower newUpper, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
      (∀ᵐ point ∂measure, newLower ≤ value point ∧ value point ≤ newUpper) ∧
      newUpper - newLower ≤ (1 - gain) * (upper - lower) + errorConstant * error := by
  have hwidth : 0 ≤ upper - lower := sub_nonneg.mpr horder
  have hgainWidth : 0 ≤ gain * (upper - lower) := mul_nonneg hgain.le hwidth
  have hgainWidthBound : gain * (upper - lower) ≤ upper - lower :=
    (mul_le_mul_of_nonneg_right hgainSmall.le hwidth).trans_eq (one_mul _)
  have herrorTerm : 0 ≤ errorConstant * error := mul_nonneg hconstant.le herror
  by_cases hpositiveWidth : 0 < upper - lower
  · by_cases hlarge : errorConstant * error ≤ upper - lower
    · rcases himprovement hpositiveWidth hlarge with hupper | hlower
      · refine ⟨lower, upper - gain * (upper - lower), le_rfl, ?_, ?_, ?_, ?_⟩
        · linarith only [hgainWidth]
        · linarith only [hgainWidthBound]
        · filter_upwards [hrange, hupper] with point hpoint hupperPoint
          exact ⟨hpoint.1, hupperPoint⟩
        · nlinarith only [herrorTerm]
      · refine ⟨lower + gain * (upper - lower), upper, ?_, le_rfl, ?_, ?_, ?_⟩
        · linarith only [hgainWidth]
        · linarith only [hgainWidthBound]
        · filter_upwards [hrange, hlower] with point hpoint hlowerPoint
          exact ⟨hlowerPoint, hpoint.2⟩
        · nlinarith only [herrorTerm]
    · refine ⟨lower, upper, le_rfl, le_rfl, horder, hrange, ?_⟩
      have hsmallWidth : upper - lower ≤ errorConstant * error := (lt_of_not_ge hlarge).le
      have hpositiveTerm : 0 ≤ (1 - gain) * (upper - lower) :=
        mul_nonneg (by linarith only [hgainSmall]) hwidth
      exact hsmallWidth.trans (le_add_of_nonneg_left hpositiveTerm)
  · have hzeroWidth : upper - lower = 0 := le_antisymm (le_of_not_gt hpositiveWidth) hwidth
    refine ⟨lower, upper, le_rfl, le_rfl, horder, hrange, ?_⟩
    rw [hzeroWidth, mul_zero, zero_add]
    exact herrorTerm

end JSPPenrose
