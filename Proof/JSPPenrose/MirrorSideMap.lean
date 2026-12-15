import JSPPenrose.MirrorPatch
import JSPPenrose.MirrorHalf

/-! The two-sided port identifies the closed half and identifies its boundary with the original terminal section. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem fold_mem (z : D.Double) : D.folded z ∈ closure U := project_mem z

theorem close_section (s : Bool) (hp : p ∈ closure U) :
    (D.port s).symm p ∈ closure (D.half s) := by
  rw [D.half_closure]
  change D.inject s p ∈ closedSide U s
  rw [D.inject_positive s hp]
  exact D.place_closed s p

theorem section_side (s : Bool) (hp : p ∈ U) : (D.port s).symm p ∈ D.half s := by
  change D.inject s p ∈ side U s
  rw [D.inject_positive s (subset_closure hp)]
  exact D.place_side s hp

theorem port_closure_iff (hz : z ∈ (D.port s).source) :
    z ∈ closure (D.half s) ↔ D.port s z ∈ closure U := by
  constructor
  · intro hh
    rw [D.half_port hh]
    exact D.fold_mem z
  intro hh
  have hi := D.close_section s hh
  rwa [(D.port s).left_inv hz] at hi

theorem port_side_iff (hz : z ∈ (D.port s).source) : z ∈ D.half s ↔ D.port s z ∈ U := by
  constructor
  · intro hh
    rw [D.half_port (subset_closure hh)]
    exact D.half_fold hh
  intro hh
  have hi := D.section_side s hh
  rwa [(D.port s).left_inv hz] at hi

theorem port_frontier_iff (hz : z ∈ (D.port s).source) :
    z ∈ frontier (D.half s) ↔ D.port s z ∈ frontier U := by
  rw [frontier,frontier,(D.half_open s).interior_eq,D.open_side.interior_eq,
    Set.mem_sdiff,Set.mem_sdiff,D.port_side_iff hz,D.port_closure_iff hz]

theorem port_fixed (hz : z ∈ frontier (D.half s)) : D.port s z ∈ frontier U :=
  (D.port_frontier_iff (D.half_source (frontier_subset_closure hz))).mp hz

theorem half_frontier_nonempty (s : Bool) : (frontier (D.half s)).Nonempty := by
  obtain ⟨p,hp⟩ := D.nonempty
  have hx : p ∈ (D.port s).target := D.contains (frontier_subset_closure hp)
  exact ⟨_,(D.port_frontier_iff ((D.port s).map_target hx)).mpr
    (by rw [(D.port s).right_inv hx]; exact hp)⟩

theorem cover_closure (z : D.Double) (s : Bool) :
    z ∈ closure (D.half s) ∨ D.reflect z ∈ closure (D.half s) := by
  rcases D.half_split z s with h|h|h
  · exact Or.inl (subset_closure h)
  · exact Or.inr (subset_closure h)
  exact Or.inl (frontier_subset_closure h)

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
