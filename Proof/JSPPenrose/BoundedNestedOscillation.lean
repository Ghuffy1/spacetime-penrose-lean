module

public import JSPPenrose.NestedOscillationIntervals

/-! Nested value intervals whose local contraction is available inside the initial value range. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set

theorem exists_nested_oscillation_intervals_between
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (regions : ℕ → Set X) (value : X → ℝ)
    (contraction : ℝ) (error : ℕ → ℝ)
    (initialLower initialUpper : ℝ) (hinitialOrder : initialLower ≤ initialUpper)
    (hinitialRange : ∀ᵐ point ∂measure.restrict (regions 0),
      initialLower ≤ value point ∧ value point ≤ initialUpper)
    (hstep : ∀ index lower upper, initialLower ≤ lower → upper ≤ initialUpper → lower ≤ upper →
      (∀ᵐ point ∂measure.restrict (regions index), lower ≤ value point ∧ value point ≤ upper) →
      ∃ newLower newUpper, lower ≤ newLower ∧ newUpper ≤ upper ∧ newLower ≤ newUpper ∧
        (∀ᵐ point ∂measure.restrict (regions (index + 1)),
          newLower ≤ value point ∧ value point ≤ newUpper) ∧
        newUpper - newLower ≤ contraction * (upper - lower) + error index) :
    ∃ lower upper : ℕ → ℝ,
      lower 0 = initialLower ∧ upper 0 = initialUpper ∧
      Monotone lower ∧ Antitone upper ∧
      (∀ index, lower index ≤ upper index) ∧
      (∀ index, ∀ᵐ point ∂measure.restrict (regions index),
        lower index ≤ value point ∧ value point ≤ upper index) ∧
      ∀ index, upper (index + 1) - lower (index + 1) ≤
        contraction * (upper index - lower index) + error index := by
  classical
  let State (index : ℕ) := {interval : ℝ × ℝ //
    initialLower ≤ interval.1 ∧ interval.2 ≤ initialUpper ∧ interval.1 ≤ interval.2 ∧
      ∀ᵐ point ∂measure.restrict (regions index), interval.1 ≤ value point ∧ value point ≤ interval.2}
  have hnext (index : ℕ) (state : State index) :
      ∃ next : State (index + 1), state.1.1 ≤ next.1.1 ∧ next.1.2 ≤ state.1.2 ∧
        next.1.2 - next.1.1 ≤ contraction * (state.1.2 - state.1.1) + error index := by
    obtain ⟨newLower, newUpper, hlower, hupper, horder, hrange, hwidth⟩ :=
      hstep index state.1.1 state.1.2 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2
    exact ⟨⟨(newLower, newUpper), state.2.1.trans hlower, hupper.trans state.2.2.1,
      horder, hrange⟩, hlower, hupper, hwidth⟩
  let initial : State 0 := ⟨(initialLower, initialUpper), le_rfl, le_rfl, hinitialOrder, hinitialRange⟩
  let next (index : ℕ) (state : State index) : State (index + 1) := (hnext index state).choose
  let sequence : (index : ℕ) → State index := fun index => Nat.rec initial next index
  have hsuccessor (index : ℕ) :
      (sequence index).1.1 ≤ (sequence (index + 1)).1.1 ∧
      (sequence (index + 1)).1.2 ≤ (sequence index).1.2 ∧
      (sequence (index + 1)).1.2 - (sequence (index + 1)).1.1 ≤
        contraction * ((sequence index).1.2 - (sequence index).1.1) + error index :=
    (hnext index (sequence index)).choose_spec
  refine ⟨fun index => (sequence index).1.1, fun index => (sequence index).1.2,
    rfl, rfl, monotone_nat_of_le_succ (fun index => (hsuccessor index).1),
    antitone_nat_of_succ_le (fun index => (hsuccessor index).2.1),
    fun index => (sequence index).2.2.2.1, fun index => (sequence index).2.2.2.2,
    fun index => (hsuccessor index).2.2⟩

end

end JSPPenrose.DeGiorgi
