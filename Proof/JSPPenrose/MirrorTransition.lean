import JSPPenrose.MirrorChart

/-! The two charts differ by the smooth ambient reflection on their entire overlap. -/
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

theorem overlap (hz : z ∈ (D.chart s).source) (ht : z ∈ (D.chart (!s)).source) :
    (D.chart s) z ∈ D.O ∧ (D.chart (!s)) z = D.R ((D.chart s) z) := by
  have ho := (D.intersection s z).mp ⟨hz,ht⟩
  change D.read s z ∈ D.O ∧ D.read (!s) z = D.R (D.read s z)
  by_cases h : z ∈ closedSide U s
  · rw [D.read_pos h]
    refine ⟨ho,?_⟩
    by_cases hn : z ∈ closedSide U (!s)
    · have ht' : z ∉ side U s := by
        rw [← Bool.not_not s,← closedSide_compl]
        simpa only [Bool.not_not,not_not,mem_compl_iff] using hn
      rw [D.read_pos hn,D.fixed _ (seam_of_closed h ht')]
    exact D.read_neg hn
  rw [D.read_neg h,D.read_pos (other_project h).2,D.twice _ ho]
  exact ⟨D.stable ho,rfl⟩

theorem transition (hz : z ∈ (D.chart s).source) (ht : z ∈ (D.chart (!s)).source) :
    (D.chart (!s) ∘ (D.chart s).symm) =ᶠ[𝓝 ((D.chart s) z)] D.R := by
  have he := (D.chart s).map_source hz
  have hh : (D.chart s).symm ((D.chart s) z) ∈ (D.chart (!s)).source := by
    rw [(D.chart s).left_inv hz]
    exact ht
  filter_upwards [(D.chart s).open_target.eventually_mem he,
    ((D.chart s).continuousAt_symm he).eventually ((D.chart (!s)).open_source.eventually_mem hh)]
    with p hp hx
  have hm := (D.overlap ((D.chart s).map_target hp) hx).2
  rw [(D.chart s).right_inv hp] at hm
  exact hm

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem flip_closed (z : SheetDouble.Space U) (s : Bool) :
    SheetDouble.flip U z ∈ closedSide U (!s) ↔ z ∈ closedSide U s := by
  obtain ⟨t,x,rfl⟩ := SheetDouble.repr z
  rw [flip_lift,lift_mem,lift_mem]
  cases t <;> cases s <;> simp

theorem flip_source (z : SheetDouble.Space U) (s : Bool) :
    SheetDouble.flip U z ∈ (D.chart (!s)).source ↔ z ∈ (D.chart s).source := by
  change SheetDouble.flip U z ∈ D.window (!s) ↔ z ∈ D.window s
  simp only [window,side,mem_union,mem_inter_iff,mem_preimage,flip_closed,flip_project]

theorem flip_chart (z : SheetDouble.Space U) (s : Bool) :
    D.chart (!s) (SheetDouble.flip U z) = D.chart s z := by
  change D.read (!s) (SheetDouble.flip U z) = D.read s z
  by_cases h : z ∈ closedSide U s
  · rw [D.read_pos h,D.read_pos ((flip_closed _ _).mpr h),flip_project]
  rw [D.read_neg h,D.read_neg ((flip_closed _ _).not.mpr h),flip_project]

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
