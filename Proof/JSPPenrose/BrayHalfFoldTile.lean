import JSPPenrose.BrayHalfRectangle
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open JSPPenrose.BrayHalf.Rectangle

namespace Tile
variable {p : Plane} {s t : Bool} {n m : ℤ}

def coord (s : Bool) (n : ℤ) (x : ℝ) : ℝ :=
  if s then 4*n + 2 - x else x - 4*n

def span (s : Bool) (n : ℤ) (p : Plane) : Plane :=
  (coord s n p.1,p.2)

def band (s : Bool) (n : ℤ) : Set Plane :=
  {p | |(span s n p).1| < 3/2}

theorem continuous (s : Bool) (n : ℤ) : Continuous (span s n) := by
  unfold span coord
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem open_band (s : Bool) (n : ℤ) : IsOpen (band s n) :=
  isOpen_lt (continuous s n).fst.abs continuous_const

theorem cover (p : Plane) : ∃ s n, p ∈ band s n := by
  let n := ⌊(p.1 + 1) / 4⌋
  have h₁ : (n : ℝ) ≤ (p.1 + 1) / 4 := Int.floor_le _
  have h₂ : (p.1 + 1) / 4 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hp : p.1 ≤ 4*n + 1
  · refine ⟨false,n,?_⟩
    change |p.1 - 4*n| < (3:ℝ)/2
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨true,n,?_⟩
  change |4*(n:ℝ) + 2 - p.1| < (3:ℝ)/2
  rw [abs_lt]
  constructor <;> linarith


theorem unique (h : p ∈ band s n) (h' : p ∈ band s m) : n = m := by
  have hl (n m : ℤ) (h : n < m) : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
  rcases lt_trichotomy n m with hnm|hnm|hnm
  · have hh := hl _ _ hnm
    cases s <;> norm_num [band,span,coord,abs_lt] at h h' <;> linarith
  · exact hnm
  have hh := hl _ _ hnm
  cases s <;> norm_num [band,span,coord,abs_lt] at h h' <;> linarith

theorem adjacent_aux (h : p ∈ band false n) (h' : p ∈ band true m) :
    (span false n p).1 + (span true m p).1 = 2 ∨
    (span false n p).1 + (span true m p).1 = -2 := by
  norm_num [band,span,coord,abs_lt] at h h' ⊢
  have hl : m ≤ n := by
    by_contra! hn
    have hm : (n:ℝ) + 1 ≤ m := by exact_mod_cast hn
    linarith
  have hr : n ≤ m + 1 := by
    by_contra! hn
    have hm : (m:ℝ) + 1 + 1 ≤ n := by exact_mod_cast hn
    linarith
  rcases (show n = m ∨ n = m + 1 by omega) with ha|ha
  · left
    rw [ha]
    ring
  right
  rw [ha,Int.cast_add,Int.cast_one]
  ring

theorem adjacent (h : p ∈ band s n) (h' : p ∈ band (!s) m) :
    (span s n p).1 + (span (!s) m p).1 = 2 ∨
    (span s n p).1 + (span (!s) m p).1 = -2 := by
  cases s
  · exact adjacent_aux h h'
  rw [add_comm]
  exact adjacent_aux h' h

structure Piece (p : Plane) where
  sheet : Bool
  index : ℤ
  valid : p ∈ band sheet index

def choose (p : Plane) : Piece p :=
  ⟨(cover p).choose,(cover p).choose_spec.choose,(cover p).choose_spec.choose_spec⟩

end Tile

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
