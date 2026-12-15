module

public import JSPPenrose.OscillationIteration
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
Dependent choice constructs actual nested value intervals from one-step
interval contractions. A fixed geometric rate bounds their widths.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set

theorem exists_nested_oscillation_intervals
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (regions : ℕ → Set X) (value : X → ℝ)
    (contraction : ℝ) (error : ℕ → ℝ)
    (initialLower initialUpper : ℝ) (hinitialOrder : initialLower ≤ initialUpper)
    (hinitialRange : ∀ᵐ point ∂measure.restrict (regions 0),
      initialLower ≤ value point ∧ value point ≤ initialUpper)
    (hstep : ∀ index lower upper, lower ≤ upper →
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
  let State (index : ℕ) := {interval : ℝ × ℝ // interval.1 ≤ interval.2 ∧
    ∀ᵐ point ∂measure.restrict (regions index), interval.1 ≤ value point ∧ value point ≤ interval.2}
  have hnext (index : ℕ) (state : State index) :
      ∃ next : State (index + 1), state.1.1 ≤ next.1.1 ∧ next.1.2 ≤ state.1.2 ∧
        next.1.2 - next.1.1 ≤ contraction * (state.1.2 - state.1.1) + error index := by
    obtain ⟨newLower, newUpper, hlower, hupper, horder, hrange, hwidth⟩ :=
      hstep index state.1.1 state.1.2 state.2.1 state.2.2
    exact ⟨⟨(newLower, newUpper), horder, hrange⟩, hlower, hupper, hwidth⟩
  let initial : State 0 := ⟨(initialLower, initialUpper), hinitialOrder, hinitialRange⟩
  let next (index : ℕ) (state : State index) : State (index + 1) := (hnext index state).choose
  let sequence : (index : ℕ) → State index := fun index => Nat.rec initial next index
  have hsuccessor (index : ℕ) :
      (sequence index).1.1 ≤ (sequence (index + 1)).1.1 ∧
      (sequence (index + 1)).1.2 ≤ (sequence index).1.2 ∧
      (sequence (index + 1)).1.2 - (sequence (index + 1)).1.1 ≤
        contraction * ((sequence index).1.2 - (sequence index).1.1) + error index := by
    exact (hnext index (sequence index)).choose_spec
  refine ⟨fun index => (sequence index).1.1, fun index => (sequence index).1.2,
    rfl, rfl, monotone_nat_of_le_succ (fun index => (hsuccessor index).1),
    antitone_nat_of_succ_le (fun index => (hsuccessor index).2.1),
    fun index => (sequence index).2.1, fun index => (sequence index).2.2,
    fun index => (hsuccessor index).2.2⟩

theorem geometric_oscillation_bound
    {oscillation : ℕ → ℝ} {contraction spatialRate rate forcingBound constant : ℝ}
    (hcontraction : 0 ≤ contraction) (hspatial : 0 ≤ spatialRate)
    (hspatialRate : spatialRate ≤ rate) (hrate : 0 ≤ rate)
    (hforcing : 0 ≤ forcingBound) (hinitial : oscillation 0 ≤ constant)
    (habsorb : forcingBound ≤ constant * (rate - contraction))
    (hstep : ∀ index, oscillation (index + 1) ≤
      contraction * oscillation index + forcingBound * spatialRate ^ index) :
    ∀ index, oscillation index ≤ constant * rate ^ index := by
  intro index
  induction index with
  | zero => simpa only [pow_zero, mul_one] using hinitial
  | succ index hinduction =>
      have hforcingPower : forcingBound * spatialRate ^ index ≤ forcingBound * rate ^ index :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hspatial hspatialRate index) hforcing
      calc
        oscillation (index + 1) ≤
            contraction * oscillation index + forcingBound * spatialRate ^ index := hstep index
        _ ≤ contraction * (constant * rate ^ index) + forcingBound * rate ^ index :=
          add_le_add (mul_le_mul_of_nonneg_left hinduction hcontraction) hforcingPower
        _ ≤ contraction * (constant * rate ^ index) +
            (constant * (rate - contraction)) * rate ^ index :=
          add_le_add_right (mul_le_mul_of_nonneg_right habsorb (pow_nonneg hrate index)) _
        _ = constant * rate ^ (index + 1) := by rw [pow_succ]; ring

end

end JSPPenrose.DeGiorgi
