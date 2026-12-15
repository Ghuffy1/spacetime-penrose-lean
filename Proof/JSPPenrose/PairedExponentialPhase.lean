module

public import JSPPenrose.ExponentialGapBounds
public import JSPPenrose.PairedPhaseCover

/-! The two signed exponential lower phases cover every bounded scalar value. -/

@[expose] public section

namespace JSPPenrose

open Filter MeasureTheory Set

theorem paired_exponential_phase_improvement
    {X : Type*} [MeasurableSpace X] (measure innerMeasure : Measure X) [IsFiniteMeasure measure]
    (value positive negative : X → ℝ) (rate bound lower upper level deficit threshold : ℝ)
    (hrate : 0 < rate) (hlower : -bound ≤ lower) (horder : lower ≤ upper) (hupper : upper ≤ bound)
    (hlevel : level ≤ rate * Real.exp (-rate * bound) * (upper - lower) / 2)
    (hpositive : positive =ᵐ[measure] fun point => Real.exp (rate * value point))
    (hnegative : negative =ᵐ[measure] fun point => Real.exp (-rate * value point))
    (htotal : 2 * threshold ≤ measure.real univ)
    (hpositivePhase : (¬ ∀ᵐ point ∂innerMeasure, positive point ≤ Real.exp (rate * upper) - deficit) →
      measure.real {point | positive point ≤ Real.exp (rate * upper) - level} < threshold)
    (hnegativePhase : (¬ ∀ᵐ point ∂innerMeasure, negative point ≤ Real.exp (-rate * lower) - deficit) →
      measure.real {point | negative point ≤ Real.exp (-rate * lower) - level} < threshold) :
    (∀ᵐ point ∂innerMeasure, positive point ≤ Real.exp (rate * upper) - deficit) ∨
      (∀ᵐ point ∂innerMeasure, negative point ≤ Real.exp (-rate * lower) - deficit) := by
  have hmidpoint := signed_exponential_midpoint_gaps rate bound lower upper hrate hlower horder hupper
  have hcover : ∀ᵐ point ∂measure,
      point ∈ {point | positive point ≤ Real.exp (rate * upper) - level} ∨
        point ∈ {point | negative point ≤ Real.exp (-rate * lower) - level} := by
    filter_upwards [hpositive, hnegative] with point hpositivePoint hnegativePoint
    rcases le_total (value point) ((upper + lower) / 2) with hbelow | habove
    · left
      change positive point ≤ _
      rw [hpositivePoint]
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbelow hrate.le)
      linarith [hmidpoint.1]
    · right
      change negative point ≤ _
      rw [hnegativePoint]
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left habove (neg_nonpos.mpr hrate.le))
      linarith [hmidpoint.2]
  by_contra hfailure
  rw [not_or] at hfailure
  exact paired_small_phases_exclude_cover measure _ _ threshold hcover htotal
    ⟨hpositivePhase hfailure.1, hnegativePhase hfailure.2⟩

theorem signed_exponential_improvement_value
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (value positive negative : X → ℝ) (rate bound lower upper deficit : ℝ)
    (hrate : 0 < rate) (hlower : -bound ≤ lower) (hupper : upper ≤ bound)
    (hvalue : ∀ᵐ point ∂measure, lower ≤ value point ∧ value point ≤ upper)
    (hpositive : positive =ᵐ[measure] fun point => Real.exp (rate * value point))
    (hnegative : negative =ᵐ[measure] fun point => Real.exp (-rate * value point))
    (himproved : (∀ᵐ point ∂measure, positive point ≤ Real.exp (rate * upper) - deficit) ∨
      (∀ᵐ point ∂measure, negative point ≤ Real.exp (-rate * lower) - deficit)) :
    (∀ᵐ point ∂measure, value point ≤ upper - deficit / (rate * Real.exp (rate * bound))) ∨
      (∀ᵐ point ∂measure, lower + deficit / (rate * Real.exp (rate * bound)) ≤ value point) := by
  rcases himproved with hpositiveBound | hnegativeBound
  · left
    filter_upwards [hvalue, hpositive, hpositiveBound] with point hpoint hformula hbound
    rw [hformula] at hbound
    have hgap : deficit ≤ Real.exp (rate * upper) - Real.exp (rate * value point) := by linarith
    have h := exponential_gap_implies_value_gap rate bound (value point) upper deficit hrate
      (hlower.trans hpoint.1) hpoint.2 hupper hgap
    linarith
  · right
    filter_upwards [hvalue, hnegative, hnegativeBound] with point hpoint hformula hbound
    rw [hformula] at hbound
    have hgap : deficit ≤ Real.exp (rate * (-lower)) - Real.exp (rate * (-value point)) := by
      simpa only [mul_neg, neg_mul] using (show deficit ≤
        Real.exp (-rate * lower) - Real.exp (-rate * value point) by linarith)
    have h := exponential_gap_implies_value_gap rate bound (-value point) (-lower) deficit hrate
      (by linarith) (by linarith) (by linarith) hgap
    linarith

end JSPPenrose
