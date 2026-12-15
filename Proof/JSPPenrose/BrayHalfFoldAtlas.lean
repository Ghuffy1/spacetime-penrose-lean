import JSPPenrose.SheetDouble
import JSPPenrose.MirrorCollar

/-! Topological reflection charts for repeated doubling.
Adapted from MirrorPlacement, MirrorProjection, MirrorChart, MirrorTransition for open sets with arbitrary components. -/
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

structure BrayFold (data : SmoothInitialData M) (U : Set M) where
  O : Set M
  R : M → M
  open_side : IsOpen U
  seed : U.Nonempty
  side_interior : U ⊆ (𝓡∂ 3).interior M
  open_room : IsOpen O
  interior : O ⊆ (𝓡∂ 3).interior M
  front : frontier U ⊆ O
  stable : MapsTo R O O
  twice : ∀ p ∈ O, R (R p) = p
  fixed : ∀ p ∈ frontier U, R p = p
  positive : ∀ p ∈ O, R p ∈ U ↔ p ∉ closure U
  smooth : ∀ p ∈ O, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ R p
  agreement : ∀ p ∈ O, FlipAgreement data R p

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

def point (p : M) : closure U := by
  classical
  exact if hp : p ∈ closure U then ⟨p,hp⟩
    else ⟨D.seed.choose,subset_closure D.seed.choose_spec⟩

theorem point_val (hp : p ∈ closure U) : (D.point p).val = p := by
  simp only [point,dite_eq_left hp]

theorem point_coe (x : closure U) : D.point x.val = x := Subtype.ext (D.point_val x.property)

def place (s : Bool) (p : M) : SheetDouble.Space U := lift U s (D.point p)

theorem place_val (s : Bool) (x : closure U) : D.place s x.val = lift U s x := by
  rw [place,D.point_coe]

theorem project_place (s : Bool) (hp : p ∈ closure U) : project U (D.place s p) = p :=
  D.point_val hp

theorem place_continuous (s : Bool) : ContinuousOn (D.place s) (closure U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (lift_continuous U s).congr (fun x => (D.place_val s x).symm)

theorem place_closed (s : Bool) (p : M) : D.place s p ∈ closedSide U s := ⟨_,rfl⟩

theorem place_side (s : Bool) (hp : p ∈ U) : D.place s p ∈ side U s :=
  ⟨D.place_closed s p,by
    change project U (D.place s p) ∈ U
    rw [D.project_place _ (subset_closure hp)]
    exact hp⟩

theorem place_same (s t : Bool) (hp : p ∈ frontier U) : D.place s p = D.place t p := by
  apply lift_eq.mpr
  rw [D.point_val (frontier_subset_closure hp)]
  exact ⟨rfl,Or.inr (fun h => hp.2 (D.open_side.interior_eq.symm.subset h))⟩

theorem place_project (hz : z ∈ closedSide U s) : D.place s (project U z) = z := by
  obtain ⟨x,rfl⟩ := hz
  exact D.place_val s x

theorem neg_side (hp : p ∈ D.O) : D.R p ∈ closure U ↔ p ∉ U := by
  have h := D.positive (D.R p) (D.stable hp)
  rw [D.twice _ hp] at h
  simp only [h,not_not]

def collar := U ∪ D.O

theorem collar_open : IsOpen D.collar := D.open_side.union D.open_room

theorem contains : closure U ⊆ D.collar := by
  intro p hp
  by_cases h : p ∈ U
  · exact Or.inl h
  exact Or.inr (D.front ⟨hp,fun hi => h (interior_subset hi)⟩)

theorem inside : D.collar ⊆ (𝓡∂ 3).interior M :=
  union_subset D.side_interior D.interior

open Classical
def inject (s : Bool) : M → SheetDouble.Space U := U.piecewise (D.place s) (D.place (!s) ∘ D.R)

theorem inject_positive (s : Bool) (hp : p ∈ closure U) : D.inject s p = D.place s p := by
  by_cases hh : p ∈ U
  · exact ite_eq_left hh
  have hf : p ∈ frontier U := ⟨hp,fun hi => hh (interior_subset hi)⟩
  rw [inject,piecewise_eq_of_notMem _ _ _ hh,Function.comp_apply,D.fixed p hf,D.place_same _ s hf]

theorem inject_negative (s : Bool) (hp : p ∉ U) :
    D.inject s p = D.place (!s) (D.R p) := ite_eq_right hp

theorem inject_continuous (s : Bool) : ContinuousOn (D.inject s) D.collar := by
  apply ContinuousOn.piecewise
  · rintro p ⟨_,hb⟩
    rw [Function.comp_apply,D.fixed _ hb]
    exact D.place_same _ _ hb
  · exact (D.place_continuous s).mono inter_subset_right
  have h (p : M) (hp : p ∈ D.collar ∩ closure Uᶜ) : p ∉ U ∧ p ∈ D.O := by
    rw [closure_compl,D.open_side.interior_eq] at hp
    exact ⟨hp.2,hp.1.resolve_left hp.2⟩
  exact (D.place_continuous (!s)).comp
    (fun p hp => (D.smooth _ (h p hp).2).continuousAt.continuousWithinAt)
    (fun p hp => (D.neg_side (h p hp).2).mpr (h p hp).1)

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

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

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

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

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData

namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace BrayFold
variable (D : BrayFold data U) {s t : Bool} {z : SheetDouble.Space U} {x : closure U}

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

end BrayFold

end JSPPenrose.FixedProfileJet.ExhaustionData
