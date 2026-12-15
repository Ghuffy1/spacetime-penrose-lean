import JSPPenrose.MirrorPlacement

/-! Projection of a two-sided chart onto the ambient manifold. -/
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

open Classical

def window (s : Bool) := side U s ∪ project U ⁻¹' D.O

def read (s : Bool) : SheetDouble.Space U → M :=
  (closedSide U s).piecewise (project U) (D.R ∘ project U)

theorem window_open (s : Bool) : IsOpen (D.window s) :=
  (side_open D.open_side s).union (D.open_room.preimage (project_continuous U))

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem seam_of_closed (hz : z ∈ closedSide U s) (hn : z ∉ side U s) :
    project U z ∈ frontier U :=
  ⟨project_mem z,fun h => hn ⟨hz,show project U z ∈ U from interior_subset h⟩⟩

theorem closed_in_window (s : Bool) : closedSide U s ⊆ D.window s := by
  intro z hz
  by_cases hh : z ∈ side U s
  · exact Or.inl hh
  exact Or.inr (D.front (seam_of_closed hz hh))

theorem read_pos (hz : z ∈ closedSide U s) : D.read s z = project U z := ite_eq_left hz

theorem read_neg (hz : z ∉ closedSide U s) : D.read s z = D.R (project U z) :=
  ite_eq_right hz

theorem read_mem (hz : z ∈ D.window s) : D.read s z ∈ D.collar := by
  by_cases hh : z ∈ closedSide U s
  · rw [D.read_pos hh]
    exact D.contains (project_mem z)
  rw [D.read_neg hh]
  exact Or.inr (D.stable (hz.resolve_left fun h => hh h.1))

theorem read_continuous (s : Bool) : ContinuousOn (D.read s) (D.window s) := by
  have h₁ : closure (closedSide U s)ᶜ ⊆ (side U s)ᶜ :=
    closure_minimal (compl_subset_compl.mpr inter_subset_left) (side_open D.open_side s).isClosed_compl
  apply ContinuousOn.piecewise
  · rintro z ⟨_,hz⟩
    have hc := (side_closed D.open_side s).frontier_subset hz
    have hn : z ∉ side U s := h₁ (frontier_subset_closure (by rw [frontier_compl]; exact hz))
    exact (D.fixed _ (seam_of_closed hc hn)).symm
  · exact (project_continuous U).continuousOn
  intro z hz
  have hr : project U z ∈ D.O := hz.1.resolve_left (h₁ hz.2)
  exact ((D.smooth _ hr).continuousAt.comp (f:=project U)
    (project_continuous U).continuousAt).continuousWithinAt

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem other_project (hz : z ∉ closedSide U s) :
    project U z ∈ U ∧ z ∈ closedSide U (!s) := by
  have h : z ∈ (closedSide U s)ᶜ := hz
  rw [closedSide_compl] at h
  exact ⟨h.2,h.1⟩

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
