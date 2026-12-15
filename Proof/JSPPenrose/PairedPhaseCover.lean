module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

/-! Two lower phases covering a finite measure space cannot both have small mass. -/

@[expose] public section

namespace JSPPenrose

open Filter MeasureTheory Set

theorem paired_small_phases_exclude_cover
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (first second : Set X) (threshold : ℝ)
    (hcover : ∀ᵐ point ∂measure, point ∈ first ∨ point ∈ second)
    (htotal : 2 * threshold ≤ measure.real univ) :
    ¬ (measure.real first < threshold ∧ measure.real second < threshold) := by
  have hunion : (univ : Set X) =ᵐ[measure] first ∪ second := by
    filter_upwards [hcover] with point hpoint
    exact ⟨fun _ => hpoint, fun _ => mem_univ _⟩
  have htotalBound : measure.real univ ≤ measure.real first + measure.real second := by
    rw [measureReal_congr hunion]
    exact measureReal_union_le first second
  rintro ⟨hfirst, hsecond⟩
  linarith

end JSPPenrose
