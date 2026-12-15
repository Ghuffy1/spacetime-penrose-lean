import JSPPenrose.BrayHalfFoldBox

/-! Smooth reflecting walls and their closed end faces. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfWallMeas : MeasurableSpace M := borel M
local instance BrayHalfWallBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}


def wallBand (a : ℝ) : Prop := 1/2 < |a| ∧ |a| < 3/2

def turn (a : ℝ) : ℝ := if 0 < a then 2-a else -2-a

theorem turn_abs (h : wallBand a) : |turn a| = 2 - |a| := by
  unfold turn
  obtain ⟨h₁,h₂⟩ := h
  split_ifs with ha
  · rw [abs_of_pos ha] at *
    rw [abs_of_pos (show 0 < 2-a by linarith)]
  rw [abs_of_nonpos (not_lt.mp ha)] at *
  rw [abs_of_neg (show -2-a < 0 by linarith)]
  ring

theorem wallBand.turn_mem (h : wallBand a) : wallBand (turn a) := by
  unfold wallBand
  rw [turn_abs h]
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> linarith

theorem wallBand.not_zero (h : wallBand a) : a ≠ 0 := abs_pos.mp (by linarith only [h.1])

theorem wallBand.turn_right (h : wallBand a) (h' : wallBand b) (hab : a + b = 2 ∨ a + b = -2) :
    b = turn a := by
  have ha := abs_lt.mp h.2
  have hb := abs_lt.mp h'.2
  unfold turn
  split_ifs with hx <;> rcases hab with he|he <;> linarith

structure Wall (data : SmoothInitialData M) where
  v : M → ℝ
  R : M → M
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ v
  regular : ∀ p, |v p| = 1 → mvfderiv (I := I₃) v p ≠ 0
  mirror : ∀ p, wallBand (v p) → v (R p) = turn (v p)
  fixed : ∀ p, |v p| = 1 → R p = p
  involutive : ∀ p, wallBand (v p) → R (R p) = p
  reflect : ∀ p, wallBand (v p) → ContMDiffAt I₃ I₃ ∞ R p
  agreement : ∀ p, wallBand (v p) → FlipAgreement data R p

namespace Wall

variable (A : Wall data)

def side := {x | |A.v x| < 1}
def room := {x | wallBand (A.v x)}
def face (a : ℝ) := {x | A.v x = a}

theorem open_side : IsOpen A.side := isOpen_lt A.smooth.continuous.abs continuous_const

theorem open_room : IsOpen A.room := by
  change IsOpen ({x | 1/2 < |A.v x|} ∩ {x | |A.v x| < 3/2})
  exact (isOpen_lt continuous_const A.smooth.continuous.abs).inter
    (isOpen_lt A.smooth.continuous.abs continuous_const)

theorem stable : MapsTo A.R A.room A.room := by
  intro p hp
  change wallBand (A.v (A.R p))
  rw [A.mirror p hp]
  exact wallBand.turn_mem hp

theorem front_subset (hp : p ∈ frontier A.side) : |A.v p| = 1 := by
  have hl : closure A.side ⊆ {x | |A.v x| ≤ 1} :=
    closure_minimal (fun x hx => (show |A.v x| < 1 from hx).le)
      (isClosed_le A.smooth.continuous.abs continuous_const)
  exact le_antisymm (hl hp.1) (not_lt.mp fun h => hp.2 (A.open_side.interior_eq.ge h))

theorem front_room : frontier A.side ⊆ A.room := by
  intro p hp
  change wallBand (A.v p)
  unfold wallBand
  rw [A.front_subset hp]
  norm_num

theorem face_mem (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hp : |A.v p| = 1) :
    p ∈ frontier A.side := by
  refine ⟨?_,fun h => (show |A.v p| < 1 from interior_subset h).ne hp⟩
  by_contra hn
  have hv : ∀ᶠ y in 𝓝 p, 1 ≤ |A.v y| :=
    (isClosed_closure.isOpen_compl.eventually_mem hn).mono fun _ hy =>
      not_lt.mp (fun h => hy (subset_closure h))
  have hd := A.smooth.mdifferentiable (by simp) p
  have hc := A.smooth.continuous.continuousAt (x:=p)
  apply A.regular p hp
  rcases abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp hp with h|h
  · have hm : IsLocalMin A.v p := by
      filter_upwards [hv,hc.eventually_const_lt (show 0 < A.v p by linarith)] with y hy hy'
      rwa [h,← abs_of_pos hy']
    exact SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum _ hd (hi p) hm
  have hm : IsLocalMin (-A.v) p := by
    filter_upwards [hv,hc.eventually_lt_const (show A.v p < 0 by linarith)] with y hy hy'
    change -A.v p ≤ -A.v y
    rw [h,neg_neg,← abs_of_neg hy']
    exact hy
  have he := SmoothInitialData.mvfderiv_eq_zero_at_interior_minimum _ hd.neg (hi p) hm
  rwa [mvfderiv_neg,neg_eq_zero] at he

theorem closed_side (hi : ∀ p : M, (I₃).IsInteriorPoint p) :
    p ∈ closure A.side ↔ |A.v p| ≤ 1 := by
  constructor
  · intro hp
    by_cases ht : p ∈ A.side
    · exact le_of_lt ht
    exact (A.front_subset ⟨hp,fun h => ht (interior_subset h)⟩).le
  intro hp
  rcases hp.eq_or_lt with he|he
  · exact frontier_subset_closure (A.face_mem hi he)
  exact subset_closure he

def fold (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hs : A.side.Nonempty) :
    BrayFold data A.side where
  O := A.room
  R := A.R
  open_side := A.open_side
  seed := hs
  side_interior := fun p _ => hi p
  open_room := A.open_room
  interior := fun p _ => hi p
  front := A.front_room
  stable := A.stable
  twice := A.involutive
  fixed := fun p hp => A.fixed _ (A.front_subset hp)
  positive := by
    intro p hp
    change |A.v (A.R p)| < 1 ↔ p ∉ closure A.side
    rw [A.mirror _ hp,turn_abs hp,A.closed_side hi]
    constructor <;> intro h <;> linarith
  smooth := A.reflect
  agreement := A.agreement

end Wall

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
