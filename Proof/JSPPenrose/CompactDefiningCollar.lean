module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! Small sublevels of a defining function remain inside a prescribed boundary neighborhood. -/

@[expose] public section

namespace JSPPenrose

open Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

theorem exists_defining_sublevel_subset (compact neighborhood : Set X)
    (hcompact : IsCompact compact) (hneighborhood : IsOpen neighborhood)
    (distance : X → ℝ) (hcontinuous : ContinuousOn distance compact)
    (hnonnegative : ∀ point ∈ compact, 0 ≤ distance point)
    (hzero : ∀ point ∈ compact, distance point = 0 → point ∈ neighborhood) :
    ∃ width > (0 : ℝ), ∀ point ∈ compact, distance point ≤ width → point ∈ neighborhood := by
  have haway : IsCompact (compact \ neighborhood) := hcompact.diff hneighborhood
  have hpositive (point : X) (hpoint : point ∈ compact \ neighborhood) : 0 < distance point := by
    apply lt_of_le_of_ne (hnonnegative point hpoint.1)
    intro hvanish
    exact hpoint.2 (hzero point hpoint.1 hvanish.symm)
  obtain ⟨lower, hlower, hlowerBound⟩ := haway.exists_forall_le'
    (hcontinuous.mono diff_subset) hpositive
  refine ⟨lower / 2, half_pos hlower, ?_⟩
  intro point hpoint hsmall
  by_contra hout
  have hlarge := hlowerBound point ⟨hpoint, hout⟩
  linarith

end JSPPenrose
