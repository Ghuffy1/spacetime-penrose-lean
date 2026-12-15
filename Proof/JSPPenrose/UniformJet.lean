import JSPPenrose.CorrectionEstimate

/-! Coordinate derivative estimates of any finite order, closed under linear combinations. -/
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

def Jet (B : T → ℝ) : ℕ → (T → E → ℝ) → Prop
  | 0, u => (∀ r, ContDiff ℝ ∞ (u r)) ∧ Estimate B u
  | n+1, u => (∀ r, ContDiff ℝ ∞ (u r)) ∧ Estimate B u ∧
      ∀ i, Jet B n (fun r => ∂ₑ i (u r))

variable {n : ℕ}

theorem Jet.smooth (h : Jet B n f) (r : T) : ContDiff ℝ ∞ (f r) := by
  cases n <;> exact h.1 r

theorem Jet.bound (h : Jet B n f) : Estimate B f := by
  cases n with
  | zero => exact h.2
  | succ => exact h.2.1

theorem Jet.part (h : Jet B (n+1) f) (i : I) :
    Jet B n (fun r => ∂ₑ i (f r)) := h.2.2 i

theorem Jet.congr (h : Jet B n f) (e : ∀ r x, f r x = g r x) : Jet B n g :=
  (show f = g from funext fun r => funext (e r)) ▸ h

theorem Jet.prev (h : Jet B (n+1) f) : Jet B n f := by
  induction n generalizing f with
  | zero => exact ⟨h.smooth,h.bound⟩
  | succ n ih => exact ⟨h.smooth,h.bound,fun i => ih (h.part i)⟩

theorem Jet.zero : Jet B n (fun _ _ => 0) := by
  induction n with
  | zero => exact ⟨fun _ => contDiff_const,Estimate.zero⟩
  | succ n ih =>
    exact ⟨fun _ => contDiff_const,Estimate.zero,
      fun i => ih.congr fun _ x => (partialDerivative_const i 0 x).symm⟩

theorem Jet.add (h : Jet B n f) (k : Jet B n g) :
    Jet B n (fun r z => f r z + g r z) := by
  have hs (r : T) := (h.smooth r).add (k.smooth r)
  induction n generalizing f g with
  | zero => exact ⟨hs,h.bound.add k.bound⟩
  | succ n ih =>
    refine ⟨hs,h.bound.add k.bound,fun i => ?_⟩
    exact (ih (h.part i) (k.part i) (fun r => ((h.part i).smooth r).add
      ((k.part i).smooth r))).congr fun r x => (part_add (h.smooth r) (k.smooth r) i x).symm

theorem Jet.sub (h : Jet B n f) (k : Jet B n g) :
    Jet B n (fun r z => f r z - g r z) := by
  induction n generalizing f g with
  | zero => exact ⟨fun r => (h.smooth r).sub (k.smooth r),h.bound.sub k.bound⟩
  | succ n ih =>
    exact ⟨fun r => (h.smooth r).sub (k.smooth r),h.bound.sub k.bound,fun i =>
      (ih (h.part i) (k.part i)).congr fun r x => (part_sub (h.smooth r) (k.smooth r) i x).symm⟩

theorem Jet.const_mul (h : Jet B n f) (a : ℝ) : Jet B n (fun r z => a * f r z) := by
  induction n generalizing f with
  | zero => exact ⟨fun r => contDiff_const.mul (h.smooth r),h.bound.const_mul a⟩
  | succ n ih =>
    exact ⟨fun r => contDiff_const.mul (h.smooth r),h.bound.const_mul a,fun i =>
      (ih (h.part i)).congr fun r x => (part_const_mul (h.smooth r) a i x).symm⟩

theorem Jet.sum {α : Type*} {s : Finset α} {F : α → T → E → ℝ} (h : ∀ i, Jet B n (F i)) :
    Jet B n (fun r x => ∑ i ∈ s, F i r x) := by
  induction n generalizing F with
  | zero => exact ⟨fun r => ContDiff.sum fun i _ => (h i).smooth r,
      Estimate.sum fun i => (h i).bound⟩
  | succ n ih =>
    refine ⟨fun r => ContDiff.sum fun i _ => (h i).smooth r,
      Estimate.sum fun i => (h i).bound,fun j => ?_⟩
    exact (ih (fun i => (h i).part j)).congr fun r x =>
      (part_sum (s := s) (fun i => (h i).smooth r) j x).symm

end JSPPenrose.RestCorrection
