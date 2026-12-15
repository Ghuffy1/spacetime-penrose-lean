import JSPPenrose.BrayHalfWallPair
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

local instance BrayHalfWallJoinMeas : MeasurableSpace M := borel M
local instance BrayHalfWallJoinBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}

namespace Wall
variable {A B C : Wall data}


def Apart (A B : Wall data) : Prop := ∀ p, A.v p = 0 ∨ B.v p = 0

theorem Apart.symm (h : A.Apart B) : B.Apart A := fun p => (h p).symm

theorem Apart.zero (h : A.Apart B) (hp : p ∈ A.room) : B.v p = 0 :=
  (h p).resolve_left (wallBand.not_zero hp)

theorem Apart.holds (h : A.Apart B) : A.Holds B :=
  fun _ hp => (h.zero (A.stable hp)).trans (h.zero hp).symm

theorem Apart.pair (h : A.Apart B) : A.Pair B :=
  ⟨h.holds,h.symm.holds,fun _ hp hq => (wallBand.not_zero hq (h.zero hp)).elim⟩

open scoped Classical in
def chooseTurn (A B : Wall data) (p : M) := if p ∈ A.room then A.R p else B.R p

theorem Apart.first (h : A.Apart B) (hp : p ∈ A.room) :
    (A.v+B.v) p = A.v p ∧ chooseTurn A B p = A.R p := by
  rw [Pi.add_apply,h.zero hp,add_zero,chooseTurn,ite_eq_left hp]
  exact ⟨rfl,rfl⟩

theorem Apart.second (h : A.Apart B) (hp : p ∈ B.room) :
    (A.v+B.v) p = B.v p ∧ chooseTurn A B p = B.R p := by
  have hn : p ∉ A.room := fun hh => wallBand.not_zero hp (h.zero hh)
  rw [Pi.add_apply,h.symm.zero hp,zero_add,chooseTurn,ite_eq_right hn]
  exact ⟨rfl,rfl⟩

theorem Apart.pick (h : A.Apart B) (hp : wallBand ((A.v+B.v) p)) :
    ∃ C : Wall data, p ∈ C.room ∧
      (∀ x ∈ C.room, (A.v+B.v) x = C.v x ∧ chooseTurn A B x = C.R x) := by
  rw [Pi.add_apply] at hp
  rcases h p with h₁|h₂
  · rw [h₁,zero_add] at hp
    exact ⟨B,hp,fun _ hx => h.second hx⟩
  rw [h₂,add_zero] at hp
  exact ⟨A,hp,fun _ hx => h.first hx⟩

def Apart.join (h : A.Apart B) : Wall data where
  v := A.v + B.v
  R := chooseTurn A B
  smooth := A.smooth.add B.smooth
  regular := by
    intro p hp
    obtain ⟨C,hc,he⟩ := h.pick (p:=p) (by unfold wallBand; rw [hp]; norm_num)
    have hh : A.v+B.v =ᶠ[𝓝 p] C.v :=
      (C.open_room.eventually_mem hc).mono fun _ hx => (he _ hx).1
    rw [(he _ hc).1] at hp
    exact (show mvfderiv (I:=I₃) (A.v+B.v) p = mvfderiv (I:=I₃) C.v p from
      hh.mfderiv_eq (I:=I₃) (I':=𝓘(ℝ,ℝ))).trans_ne (C.regular _ hp)
  mirror := by
    intro p hp
    obtain ⟨C,hc,he⟩ := h.pick hp
    rw [(he _ hc).2,(he _ (C.stable hc)).1,(he _ hc).1,C.mirror _ hc]
  fixed := by
    intro p hp
    obtain ⟨C,hc,he⟩ := h.pick (p:=p) (by unfold wallBand; rw [hp]; norm_num)
    rw [(he _ hc).2,C.fixed _ ((congrArg abs (he _ hc).1).symm.trans hp)]
  involutive := by
    intro p hp
    obtain ⟨C,hc,he⟩ := h.pick hp
    rw [(he _ hc).2,(he _ (C.stable hc)).2,C.involutive _ hc]
  reflect := by
    intro p hp
    obtain ⟨C,hc,he⟩ := h.pick hp
    exact (C.reflect _ hc).congr_of_eventuallyEq
      ((C.open_room.eventually_mem hc).mono fun _ hx => (he _ hx).2)
  agreement := by
    intro p hp
    obtain ⟨C,hc,he⟩ := h.pick hp
    exact (C.agreement _ hc).germ
      ((C.open_room.eventually_mem hc).mono fun _ hx => (he _ hx).2)

end Wall

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
