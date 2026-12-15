import JSPPenrose.MomentumCorrectionBounds
import JSPPenrose.CorrectionResidualBounds

/-! Addition of uniformly controlled compact symmetric stresses on an open set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

def Solvable (Ω : Set E) (B : T → ℝ) (f : T → E → ℝ) : Prop :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ ∃ A : T → Field,
    JetField B 2 A ∧ (∀ r, Symmetric (A r)) ∧ (∀ r, Localized (A r) K) ∧
    ∀ r x, doubleDiv (A r) x = f r x

theorem JetField.regular {A : T → Field} {n : ℕ} (h : JetField B n A) (r : T) :
    Regular (A r) := fun i j => (h i j).smooth r

theorem doubleDiv_add {A H : Field} (ha : Regular A) (hh : Regular H) (x : E) :
    doubleDiv (fun i j z => A i j z + H i j z) x = doubleDiv A x + doubleDiv H x := by
  have he (i j : I) : ∂ₑ j (fun z => A i j z + H i j z) =
      fun z => ∂ₑ j (A i j) z + ∂ₑ j (H i j) z := funext (part_add (ha i j) (hh i j) j)
  unfold doubleDiv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [he,part_add (smooth_partial (ha i j) j) (smooth_partial (hh i j) j)]

variable {Ω : Set E} {u v : T → E → ℝ}

theorem Solvable.congr (h : Solvable Ω B u) (he : ∀ r x, u r x = v r x) :
    Solvable Ω B v :=
  (show u = v from funext fun r => funext (he r)) ▸ h

theorem Solvable.zero : Solvable Ω B (fun _ _ => 0) := by
  refine ⟨∅,isCompact_empty,empty_subset _,fun _ _ _ _ => 0,fun _ _ => Jet.zero,
    fun _ _ _ => rfl,fun _ _ _ => ?_,fun _ _ => ?_⟩
  · simp
  · have h (i : I) : ∂ₑ i (fun _ => 0) = fun _ => 0 := funext (partialDerivative_const i 0)
    simp [doubleDiv,h]

theorem Solvable.add (hu : Solvable Ω B u) (hv : Solvable Ω B v) :
    Solvable Ω B (fun r x => u r x + v r x) := by
  obtain ⟨K,hk,hk',A,ha,has,hal,he⟩ := hu
  obtain ⟨L,hl,hl',H,hh,hhs,hhl,hf⟩ := hv
  refine ⟨K ∪ L,hk.union hl,union_subset hk' hl',fun r i j x => A r i j x + H r i j x,
    fun i j => (ha i j).add (hh i j),?_,?_,?_⟩
  · intro r i j
    simp only [has r i j,hhs r i j]
  · intro r i j
    refine closure_minimal ?_ (hk.isClosed.union hl.isClosed)
    intro x hx
    by_contra hn
    have a : A r i j x = 0 := by
      by_contra h
      exact hn (Or.inl (hal r i j (subset_tsupport _ h)))
    have b : H r i j x = 0 := by
      by_contra h
      exact hn (Or.inr (hhl r i j (subset_tsupport _ h)))
    exact hx (by simp [a,b])
  · intro r x
    rw [doubleDiv_add (ha.regular r) (hh.regular r),he,hf]

end JSPPenrose.RestCorrection
