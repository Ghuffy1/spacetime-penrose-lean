import JSPPenrose.BrayHalfFoldTransport

/-! A second cut compatible with the local reflection passes to the double. -/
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

local instance BrayHalfFoldInvariantMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldInvariantBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldInvariantDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldInvariantDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


def Invariant (V : Set M) : Prop := ∀ p ∈ A.O, A.R p ∈ V ↔ p ∈ V

structure Compatible (B : BrayFold data V) : Prop where
  side : A.Invariant V
  room : A.Invariant B.O
  side' : B.Invariant U
  room' : B.Invariant A.O
  commute : ∀ p ∈ A.O, p ∈ B.O → A.R (B.R p) = B.R (A.R p)

variable {A}

theorem Compatible.symm (h : A.Compatible B) : B.Compatible A :=
  ⟨h.side',h.room',h.side,h.room,fun p hp hq => (h.commute p hq hp).symm⟩

theorem Invariant.closed (h : A.Invariant V) : A.Invariant (closure V) := by
  have hf (x : M) (hx : x ∈ A.O) (hv : x ∈ closure V) : A.R x ∈ closure V := by
    apply mem_closure_iff_nhds.mpr
    intro L hL
    obtain ⟨y,⟨hy,hl⟩,hy'⟩ := mem_closure_iff_nhds.mp hv _
      (inter_mem (A.open_room.mem_nhds hx) ((A.smooth _ hx).continuousAt.preimage_mem_nhds hL))
    exact ⟨A.R y,hl,(h _ hy).mpr hy'⟩
  intro x hx
  exact ⟨fun hh => by simpa only [A.twice x hx] using hf _ (A.stable hx) hh,hf x hx⟩

theorem Invariant.union (h : A.Invariant V) (h' : A.Invariant W) : A.Invariant (V ∪ W) :=
  fun _ hp => or_congr (h _ hp) (h' _ hp)

theorem Invariant.port (h : A.Invariant V) (hz : z ∈ (A.port s).source) :
    A.port s z ∈ V ↔ A.folded z ∈ V := by
  by_cases hx : z ∈ closure (A.half s)
  · rw [A.half_port hx]
  have hn : z ∉ closedSide U s := fun he => hx ((A.half_closure s).symm.subset he)
  have ho : A.folded z ∈ A.O :=
    (show z ∈ A.window s from hz).resolve_left (fun hh => hx (subset_closure hh))
  change A.read s z ∈ V ↔ project U z ∈ V
  rw [A.read_neg hn]
  exact h _ ho

theorem Invariant.close_port (h : A.Invariant V) (hz : z ∈ (A.port s).source) :
    z ∈ closure (A.folded ⁻¹' V) ↔ A.port s z ∈ closure V := by
  constructor
  · intro ht
    exact (h.closed.port hz).mpr ((closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage A.folded.continuous)) ht)
  intro hp
  apply mem_closure_iff_nhds.mpr
  intro L hL
  have hn := (A.port s).continuousAt_symm ((A.port s).map_source hz)
  have hm : (A.port s).symm ⁻¹' L ∈ 𝓝 (A.port s z) :=
    hn.preimage_mem_nhds (by rwa [(A.port s).left_inv hz])
  obtain ⟨x,⟨hx,hl⟩,hv⟩ := mem_closure_iff_nhds.mp hp _
    (inter_mem ((A.port s).open_target.mem_nhds ((A.port s).map_source hz))
      hm)
  refine ⟨(A.port s).symm x,hl,(h.port ((A.port s).map_target hx)).mp ?_⟩
  rwa [(A.port s).right_inv hx]

theorem Invariant.front_port (h : A.Invariant V) (ho : IsOpen V)
    (hz : z ∈ (A.port s).source) :
    z ∈ frontier (A.folded ⁻¹' V) ↔ A.port s z ∈ frontier V := by
  rw [frontier,frontier,(ho.preimage A.folded.continuous).interior_eq,ho.interior_eq,
    Set.mem_sdiff,Set.mem_sdiff,h.close_port hz,h.port hz,mem_preimage]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
