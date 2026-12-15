import JSPPenrose.BrayHalfFoldInvariant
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

local instance BrayHalfFoldActionMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldActionBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldActionDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldActionDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


def action (B : BrayFold data V) (z : A.Double) : A.Double :=
  (A.port (A.branch z)).symm (B.R (A.port (A.branch z) z))

theorem room_port (hz : z ∈ (A.port s).source) :
    A.port s z ∈ A.O ↔ A.folded z ∈ A.O :=
  Invariant.port (A := A) (fun _ ho => iff_of_true (A.stable ho) ho) hz

theorem other_source (hz : z ∈ (A.port s).source) (ho : A.port s z ∈ A.O) :
    z ∈ (A.port (!s)).source :=
  Or.inr ((A.room_port hz).mp ho)

variable {A}

theorem Compatible.turn_target (h : A.Compatible B) (hz : z ∈ (A.port s).source)
    (hb : A.folded z ∈ B.O) : B.R (A.port s z) ∈ (A.port s).target :=
  ((h.side'.union h.room') _ ((h.room.port hz).mpr hb)).mpr ((A.port s).map_source hz)

theorem Compatible.action_chart (h : A.Compatible B) (hz : z ∈ (A.port s).source)
    (hb : A.folded z ∈ B.O) :
    A.action B z = (A.port s).symm (B.R (A.port s z)) := by
  unfold action
  by_cases he : A.branch z = s
  · rw [he]
  have he' : A.branch z = !s := by cases s <;> cases h' : A.branch z <;> simp_all
  have ht := A.branch_mem z
  rw [he'] at ht ⊢
  have hx := (A.port_overlap hz ht).1
  have hp := (h.room.port hz).mpr hb
  have hh := h.turn_target hz hb
  let w := (A.port s).symm (B.R (A.port s z))
  have hw : w ∈ (A.port s).source := (A.port s).map_target hh
  have hw' : A.port s w = B.R (A.port s z) := (A.port s).right_inv hh
  have ht' := A.other_source hw (by rw [hw']; exact (h.room' _ hp).mpr hx)
  have hq : A.port (!s) w = B.R (A.port (!s) z) := by
    rw [(A.port_overlap hw ht').2.self_of_nhds,(A.port_overlap hz ht).2.self_of_nhds,
      Function.comp_apply,Function.comp_apply,hw',h.commute _ hx hp]
  rw [← hq]
  exact (A.port (!s)).left_inv ht'

theorem Compatible.action_source (h : A.Compatible B) (hz : z ∈ (A.port s).source)
    (hb : A.folded z ∈ B.O) : A.action B z ∈ (A.port s).source := by
  rw [h.action_chart hz hb]
  exact (A.port s).map_target (h.turn_target hz hb)

theorem Compatible.action_read (h : A.Compatible B) (hz : z ∈ (A.port s).source)
    (hb : A.folded z ∈ B.O) :
    A.port s (A.action B z) = B.R (A.port s z) := by
  rw [h.action_chart hz hb]
  exact (A.port s).right_inv (h.turn_target hz hb)

theorem Compatible.action_closed (h : A.Compatible B) (hz : z ∈ closure (A.half s))
    (hb : A.folded z ∈ B.O) : A.action B z ∈ closure (A.half s) := by
  have hs := A.half_source hz
  rw [A.port_closure_iff (h.action_source hs hb),h.action_read hs hb,
    h.side'.closed _ ((h.room.port hs).mpr hb)]
  exact (A.port_closure_iff hs).mp hz

theorem Compatible.action_folded (h : A.Compatible B) (hb : A.folded z ∈ B.O) :
    A.folded (A.action B z) = B.R (A.folded z) := by
  obtain ⟨s,hz⟩ : ∃ s, z ∈ closure (A.half s) := by
    by_cases hs : z ∈ closure (A.half false)
    · exact ⟨false,hs⟩
    exact ⟨true,subset_closure ((A.half_other false).subset hs)⟩
  rw [← A.half_port (h.action_closed hz hb),h.action_read (A.half_source hz) hb,
    A.half_port hz]

theorem Compatible.action_smooth (h : A.Compatible B) (hb : A.folded z ∈ B.O) :
    ContMDiffAt I₃ I₃ ∞ (A.action B) z := by
  obtain ⟨s,hz⟩ := A.port_cover z
  have hs := (A.port_back_at (h.turn_target hz hb)).comp z
    ((B.smooth _ ((h.room.port hz).mpr hb)).comp z (A.port_at hz))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(A.port s).open_source.eventually_mem hz,
    (B.open_room.preimage A.folded.continuous).eventually_mem hb] with w hw hw'
  exact h.action_chart hw hw'

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
