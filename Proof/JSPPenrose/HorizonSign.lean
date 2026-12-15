module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace JSPPenrose

inductive HorizonSign where
  | future
  | past
  deriving DecidableEq

def HorizonSign.factor : HorizonSign → ℝ
  | .future => 1
  | .past => -1

def HorizonSign.opposite : HorizonSign → HorizonSign
  | .future => .past
  | .past => .future

def nullExpansion (sign : HorizonSign) (meanCurvature tangentialTrace : ℝ) : ℝ :=
  meanCurvature + sign.factor * tangentialTrace

@[simp] theorem opposite_opposite (sign : HorizonSign) : sign.opposite.opposite = sign := by
  cases sign <;> rfl

@[simp] theorem nullExpansion_future (H P : ℝ) :
    nullExpansion .future H P = H + P := by
  simp [nullExpansion, HorizonSign.factor]

@[simp] theorem nullExpansion_past (H P : ℝ) :
    nullExpansion .past H P = H - P := by
  simp [nullExpansion, HorizonSign.factor, sub_eq_add_neg]

theorem nullExpansion_timeReversal (sign : HorizonSign) (H P : ℝ) :
    nullExpansion sign.opposite H (-P) = nullExpansion sign H P := by
  cases sign <;> simp [HorizonSign.opposite, nullExpansion, HorizonSign.factor]

theorem both_expansions_zero_iff (H P : ℝ) :
    (nullExpansion .future H P = 0 ∧ nullExpansion .past H P = 0) ↔ H = 0 ∧ P = 0 := by
  simp only [nullExpansion_future, nullExpansion_past]
  constructor
  · rintro ⟨hfuture, hpast⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem marginal_timeReversal_iff (sign : HorizonSign) (H P : ℝ) :
    nullExpansion sign.opposite H (-P) = 0 ↔ nullExpansion sign H P = 0 := by
  rw [nullExpansion_timeReversal]

/-- A single sign is assigned to each entire boundary component. -/
def componentwiseMarginal {Point : Type*} (components : Set (Set Point))
    (meanCurvature tangentialTrace : Point → ℝ) : Prop :=
  ∀ component ∈ components, ∃ sign : HorizonSign,
    ∀ point ∈ component, nullExpansion sign (meanCurvature point) (tangentialTrace point) = 0

theorem componentwiseMarginal_iff {Point : Type*} (components : Set (Set Point))
    (H P : Point → ℝ) :
    componentwiseMarginal components H P ↔
      ∀ component ∈ components,
        (∀ point ∈ component, H point + P point = 0) ∨
        (∀ point ∈ component, H point - P point = 0) := by
  constructor
  · intro h component hcomponent
    obtain ⟨sign, hsign⟩ := h component hcomponent
    cases sign with
    | future => exact Or.inl (by simpa using hsign)
    | past => exact Or.inr (by simpa using hsign)
  · intro h component hcomponent
    rcases h component hcomponent with hfuture | hpast
    · exact ⟨.future, by simpa using hfuture⟩
    · exact ⟨.past, by simpa using hpast⟩

end JSPPenrose
