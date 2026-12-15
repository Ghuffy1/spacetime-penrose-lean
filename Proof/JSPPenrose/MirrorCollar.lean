import JSPPenrose.StripRoom

/-! The smooth involution exchanging the two sides in a neighborhood of the entire terminal section. -/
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

structure MirrorCollar (data : SmoothInitialData M) (U : Set M) where
  O : Set M
  R : M → M
  open_side : IsOpen U
  connected : IsConnected U
  side_interior : U ⊆ (𝓡∂ 3).interior M
  open_room : IsOpen O
  interior : O ⊆ (𝓡∂ 3).interior M
  front : frontier U ⊆ O
  nonempty : (frontier U).Nonempty
  stable : MapsTo R O O
  twice : ∀ p ∈ O, R (R p) = p
  fixed : ∀ p ∈ frontier U, R p = p
  positive : ∀ p ∈ O, R p ∈ U ↔ p ∉ closure U
  smooth : ∀ p ∈ O, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ R p
  agreement : ∀ p ∈ O, FlipAgreement data R p

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] {altered : SmoothInitialData M} {C κ r : ℝ}
    {L : SheetStrip data altered U F V C κ S}
    (hr : L.RoomSize r)

namespace SheetStrip.RoomSize

omit [IsManifold (𝓡 2) ∞ S]
include hr
theorem target (hp : p ∈ L.room r) : turn (L.e p) ∈ L.e.target := by
  have hh := hr.width
  apply L.box
  refine ⟨⟨?_,?_⟩,mem_univ _⟩ <;> simp only [turn] <;> linarith only [hp.2.1,hp.2.2,hh]

theorem stable (hp : p ∈ L.room r) : stripTurn L.e p ∈ L.room r := by
  have hh := hr.target hp
  refine ⟨L.e.map_target hh,?_⟩
  rw [stripTurn_time L.e hh]
  constructor <;> simp only [turn] <;> linarith only [hp.2.1,hp.2.2]

theorem positive_side (hp : p ∈ L.room r) : stripTurn L.e p ∈ U ↔ p ∉ closure U := by
  rw [L.region _ (hr.stable hp).1,L.closure_time hp.1,stripTurn_time L.e (hr.target hp)]
  simp only [turn,not_le]
  constructor <;> intro h <;> linarith

end SheetStrip.RoomSize

variable [CompactSpace S] [Nonempty S] [T2Space M]

def SheetStrip.mirror (L : SheetStrip data altered U F V C κ S)
    (h : ExteriorSide U F) (hr : L.RoomSize r) : MirrorCollar altered U := by
  refine ⟨L.room r,stripTurn L.e,h.open_side,h.connected,h.inside,L.room_open r,
    fun _ hp => L.inside hp.1,?_,?_,fun _ hp => hr.stable hp,
    fun _ hp => stripTurn_twice L.e hp.1 (hr.target hp),?_,fun _ hp => hr.positive_side hp,
    fun _ hp => stripTurn_smooth L.e L.forward L.backward hp.1 (hr.target hp),hr.metric⟩
  · intro p hp
    obtain ⟨hx,ht⟩ := (L.frontier_iff h).mp hp
    exact ⟨hx,by linarith only [hr.positive,ht],by linarith only [hr.positive,ht]⟩
  · obtain ⟨z⟩ := ‹Nonempty S›
    have ht := L.seam_box (x:=(-1,z)) rfl
    exact ⟨_,(L.frontier_iff h).mpr
      ⟨L.e.map_target ht,by rw [L.e.right_inv ht]⟩⟩
  intro p hp
  obtain ⟨hx,ht⟩ := (L.frontier_iff h).mp hp
  exact stripTurn_fixed _ hx ht

end JSPPenrose.FixedProfileJet.ExhaustionData
