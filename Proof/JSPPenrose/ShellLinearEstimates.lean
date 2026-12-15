import JSPPenrose.ShellJets

/-! Addition and trace reversal preserve the restricted jet estimates. -/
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

variable {f g : T → E → ℝ}

variable {K : Set E} {n : ℕ}

theorem ShellJet.congr (h : ShellJet B K n f) (e : ∀ r x, f r x = g r x) : ShellJet B K n g :=
  (show f = g from funext fun r => funext (e r)) ▸ h

theorem Jet.restrict (h : Jet B n f) (K : Set E) : ShellJet B K n f := by
  induction n generalizing f with
  | zero => exact ⟨h.smooth,h.bound.comp Subtype.val⟩
  | succ n ih => exact ⟨h.smooth,h.bound.comp Subtype.val,fun i => ih (h.part i)⟩

theorem ShellJet.sub (h : ShellJet B K n f) (k : ShellJet B K n g) :
    ShellJet B K n (fun r z => f r z - g r z) := by
  induction n generalizing f g with
  | zero => exact ⟨fun r => (h.smooth r).sub (k.smooth r),h.bound.sub k.bound⟩
  | succ n ih =>
    exact ⟨fun r => (h.smooth r).sub (k.smooth r),h.bound.sub k.bound,fun i =>
      (ih (h.part i) (k.part i)).congr fun r x => (part_sub (h.smooth r) (k.smooth r) i x).symm⟩

theorem ShellJet.sum {α : Type*} {s : Finset α} {F : α → T → E → ℝ}
    (h : ∀ i, ShellJet B K n (F i)) :
    ShellJet B K n (fun r x => ∑ i ∈ s, F i r x) := by
  induction n generalizing F with
  | zero => exact ⟨fun r => ContDiff.sum fun i _ => (h i).smooth r,
      Estimate.sum (F := fun i r (x : K) => F i r x.val) fun i => (h i).bound⟩
  | succ n ih =>
    refine ⟨fun r => ContDiff.sum fun i _ => (h i).smooth r,
      Estimate.sum (F := fun i r (x : K) => F i r x.val) fun i => (h i).bound,fun j => ?_⟩
    exact (ih (fun i => (h i).part j)).congr fun r x =>
      (part_sum (s := s) (fun i => (h i).smooth r) j x).symm

def ShellField (B : T → ℝ) (K : Set E) (n : ℕ) (A : T → Field) : Prop :=
  ∀ i j, ShellJet B K n (fun r => A r i j)

variable {A H : T → Field}

theorem ShellField.regular (h : ShellField B K n A) (r : T) : Regular (A r) :=
  fun i j => (h i j).smooth r

theorem ShellField.trace (h : ShellField B K n A) :
    ShellField B K n (fun r => traceChange 1 (A r)) := by
  intro i j
  have ht : ShellJet B K n (fun r => traceFlat (A r)) :=
    ShellJet.sum (F := fun k r => A r k k) (fun k => h k k)
  by_cases he : i = j
  · exact ((h i j).sub ht).congr fun r x => by simp [traceChange,he]
  · exact (h i j).congr fun r x => by simp [traceChange,he]

theorem ShellField.sub (h : ShellField B K n A) (k : ShellField B K n H) :
    ShellField B K n (fun r => A r - H r) := fun i j => (h i j).sub (k i j)

end JSPPenrose.RestCorrection
