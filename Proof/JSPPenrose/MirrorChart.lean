import JSPPenrose.MirrorProjection

/-! Two open charts on the double with the same target in the original smooth manifold. -/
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
variable (D : MirrorCollar data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

theorem inject_mem (s : Bool) (hp : p ∈ D.collar) : D.inject s p ∈ D.window s := by
  by_cases hh : p ∈ closure U
  · rw [D.inject_positive s hh]
    exact D.closed_in_window _ (D.place_closed _ _)
  have hn : p ∉ U := fun h => hh (subset_closure h)
  have ho : p ∈ D.O := hp.resolve_left hn
  rw [D.inject_negative s hn]
  right
  change project U (D.place (!s) (D.R p)) ∈ D.O
  rw [D.project_place _ ((D.neg_side ho).mpr hn)]
  exact D.stable ho

theorem read_inject (s : Bool) (hp : p ∈ D.collar) : D.read s (D.inject s p) = p := by
  by_cases hh : p ∈ closure U
  · rw [D.inject_positive s hh,D.read_pos (D.place_closed s p),D.project_place _ hh]
  have hn : p ∉ U := fun h => hh (subset_closure h)
  have ho : p ∈ D.O := hp.resolve_left hn
  have hm := D.place_side (!s) ((D.positive p ho).mpr hh)
  rw [← closedSide_compl] at hm
  rw [D.inject_negative s hn,D.read_neg (show D.place (!s) (D.R p) ∉ closedSide U s from hm),
    D.project_place _ ((D.neg_side ho).mpr hn),D.twice p ho]

theorem inject_read (hz : z ∈ D.window s) : D.inject s (D.read s z) = z := by
  by_cases hh : z ∈ closedSide U s
  · rw [D.read_pos hh,D.inject_positive s (project_mem z),D.place_project hh]
  have ho : project U z ∈ D.O := hz.resolve_left fun h => hh h.1
  have hn : D.R (project U z) ∉ U := fun h => (D.positive _ ho).mp h (project_mem z)
  rw [D.read_neg hh,D.inject_negative s hn,D.twice _ ho,D.place_project (other_project hh).2]

def chart (s : Bool) : OpenPartialHomeomorph (SheetDouble.Space U) M where
  toFun := D.read s
  invFun := D.inject s
  source := D.window s
  target := D.collar
  map_source' := fun _ => D.read_mem
  map_target' := fun _ => D.inject_mem s
  left_inv' := fun _ => D.inject_read
  right_inv' := fun _ => D.read_inject s
  open_source := D.window_open s
  open_target := D.collar_open
  continuousOn_toFun := D.read_continuous s
  continuousOn_invFun := D.inject_continuous s

theorem cover (z : SheetDouble.Space U) : ∃ s, z ∈ (D.chart s).source := by
  obtain ⟨s,x,rfl⟩ := SheetDouble.repr z
  exact ⟨s,D.closed_in_window s ⟨x,rfl⟩⟩

theorem intersection (s : Bool) (z : SheetDouble.Space U) :
    z ∈ (D.chart s).source ∩ (D.chart (!s)).source ↔ project U z ∈ D.O := by
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra hn
    have hx := (show z ∈ D.window s from h₁).resolve_right hn
    have hy := (show z ∈ D.window (!s) from h₂).resolve_right hn
    rw [← closedSide_compl] at hy
    exact hy hx.1
  exact fun h => ⟨Or.inr h,Or.inr h⟩

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
