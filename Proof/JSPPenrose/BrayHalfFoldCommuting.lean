import JSPPenrose.BrayHalfFoldLift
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

local instance BrayHalfFoldCommutingMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldCommutingBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldCommutingDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldCommutingDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


variable {A}

theorem Compatible.lift_invariant (h : A.Compatible B) (hs : (U ∩ V).Nonempty)
    (hh : B.Invariant W) : (h.lift hs).Invariant (A.folded ⁻¹' W) := by
  intro z hz
  change A.folded (A.action B z) ∈ W ↔ A.folded z ∈ W
  rw [h.action_folded hz]
  exact hh _ hz

theorem Compatible.action_commute (h : A.Compatible B) (h' : A.Compatible C)
    (hc : B.Compatible C) (hb : A.folded z ∈ B.O) (hd : A.folded z ∈ C.O) :
    A.action B (A.action C z) = A.action C (A.action B z) := by
  obtain ⟨s,hz⟩ := A.port_cover z
  have hb' : A.folded (A.action C z) ∈ B.O := by
    rw [h'.action_folded hd]
    exact (hc.room' _ hd).mpr hb
  have hd' : A.folded (A.action B z) ∈ C.O := by
    rw [h.action_folded hb]
    exact (hc.room _ hb).mpr hd
  have hz' := h.action_source hz hb
  have hz'' := h'.action_source hz hd
  apply (A.port s).injOn (h.action_source hz'' hb') (h'.action_source hz' hd')
  rw [h.action_read hz'' hb',h'.action_read hz' hd',h.action_read hz hb,h'.action_read hz hd]
  exact hc.commute _ ((h.room.port hz).mpr hb) ((h'.room.port hz).mpr hd)

theorem Compatible.lift_pair (h : A.Compatible B) (h' : A.Compatible C)
    (hc : B.Compatible C) (hs : (U ∩ V).Nonempty) (ht : (U ∩ W).Nonempty) :
    (h.lift hs).Compatible (h'.lift ht) :=
  ⟨h.lift_invariant hs hc.side,h.lift_invariant hs hc.room,
    h'.lift_invariant ht hc.side',h'.lift_invariant ht hc.room',
    fun _ hb hd => h.action_commute h' hc hb hd⟩

structure Box (data : SmoothInitialData M) (U V W : Set M) where
  first : BrayFold data U
  second : BrayFold data V
  third : BrayFold data W
  ab : first.Compatible second
  ac : first.Compatible third
  bc : second.Compatible third
  seed : (U ∩ (V ∩ W)).Nonempty
  compact : IsCompact (closure U ∩ (closure V ∩ closure W))

namespace Box
variable (P : Box data U V W)

def mid : BrayFold P.first.doubled (P.first.folded ⁻¹' V) :=
  P.ab.lift (P.seed.mono (fun _ (hx : _ ∈ U ∩ (V ∩ W)) => ⟨hx.1,hx.2.1⟩))

def last : BrayFold P.first.doubled (P.first.folded ⁻¹' W) :=
  P.ac.lift (P.seed.mono (fun _ (hx : _ ∈ U ∩ (V ∩ W)) => ⟨hx.1,hx.2.2⟩))

theorem crosses : P.mid.Compatible P.last :=
  P.ab.lift_pair P.ac P.bc (P.seed.mono (fun _ (hx : _ ∈ U ∩ (V ∩ W)) => ⟨hx.1,hx.2.1⟩))
    (P.seed.mono (fun _ (hx : _ ∈ U ∩ (V ∩ W)) => ⟨hx.1,hx.2.2⟩))

theorem inside : ((P.first.folded ⁻¹' V) ∩ (P.first.folded ⁻¹' W)).Nonempty := by
  rw [← preimage_inter]
  exact P.first.lifted_seed P.seed

def top : BrayFold P.mid.doubled (P.mid.folded ⁻¹' (P.first.folded ⁻¹' W)) :=
  P.crosses.lift P.inside

end Box

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
