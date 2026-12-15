import JSPPenrose.SheetDouble
import JSPPenrose.MirrorCollar

/-! One-sided placement on the closed sheet and placement across the seam by reflection. -/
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

def point (p : M) : closure U := by
  classical
  exact if hp : p ∈ closure U then ⟨p,hp⟩
    else ⟨D.connected.nonempty.choose,subset_closure D.connected.nonempty.choose_spec⟩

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

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
