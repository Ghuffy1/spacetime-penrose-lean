import JSPPenrose.BrayHalfFoldTail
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

local instance BrayHalfCropMeas : MeasurableSpace M := borel M
local instance BrayHalfCropBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfCropDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfCropDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


def crop (c : SmoothCoordinateChart M) (T S : ℝ) :=
  cube (A.endChart false c) T ∩ ballSide (A.endChart true c) S

def sideRegion (c : SmoothCoordinateChart M) (T S : ℝ) (s : Bool) :=
  if s then ballSide c S else cube c T

theorem Tail.open_region (h : Tail U c r) (ht : r < T) (hs : r < S) (s : Bool) :
    IsOpen (sideRegion c T S s) := by
  cases s
  · exact h.cube_open ht
  exact h.ball_open hs

theorem other_small (h : Tail U c r) (hz : z ∈ A.half s)
    (he : z ∈ (A.endChart (!s) c).chart.source) :
    ‖(A.endChart (!s) c).chart z‖ ≤ r := by
  by_contra! hn
  have hx : z ∈ chartOuterTail (A.endChart (!s) c) r := ⟨he,hn⟩
  rw [A.tail_eq _ h.inside] at hx
  exact (A.half_other s).symm.subset hx.1 (subset_closure hz)


theorem ball_pull (hz : z ∈ A.half s) :
    z ∈ ballSide (A.endChart s c) S ↔ A.folded z ∈ ballSide c S := by
  change ((z ∈ (A.port s).source ∧ A.port s z ∈ c.chart.source) →
    ‖c.chart (A.port s z)‖ < S) ↔ A.folded z ∈ ballSide c S
  rw [A.half_port (subset_closure hz)]
  exact ⟨fun h hx => h ⟨A.half_source (subset_closure hz),hx⟩,fun h hx => h hx.2⟩

theorem cube_pull (hz : z ∈ A.half s) :
    z ∈ cube (A.endChart s c) T ↔ A.folded z ∈ cube c T := by
  change ((z ∈ (A.port s).source ∧ A.port s z ∈ c.chart.source) →
    ∀ i : Fin 3, |c.chart (A.port s z) i| < T) ↔ A.folded z ∈ cube c T
  rw [A.half_port (subset_closure hz)]
  exact ⟨fun h hx => h ⟨A.half_source (subset_closure hz),hx⟩,fun h hx => h hx.2⟩

theorem crop_mem (h : Tail U c r) (ht : r < T) (hs : r < S) (hz : z ∈ A.half s) :
    z ∈ A.crop c T S ↔ A.folded z ∈ sideRegion c T S s := by
  cases s
  · refine ⟨fun hx => (A.cube_pull hz).mp hx.1,fun hx => ⟨(A.cube_pull hz).mpr hx,?_⟩⟩
    exact fun he => (A.other_small h hz he).trans_lt hs
  refine ⟨fun hx => (A.ball_pull hz).mp hx.2,fun hx => ⟨?_,(A.ball_pull hz).mpr hx⟩⟩
  intro he i
  have hh : |(A.endChart false c).chart z i| ≤ ‖(A.endChart false c).chart z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ((A.endChart false c).chart z) i
  exact hh.trans_lt ((A.other_small h hz he).trans_lt ht)

theorem crop_nonzero (h : Tail U c r) (ht : r < T) (hs : r < S)
    (hu : Continuous u) (hz : z ∈ A.crop c T S) (hne : u z ≠ 0) :
    ∃ s, ∃ x ∈ A.slice s (sideRegion c T S s), u x ≠ 0 := by
  obtain ⟨s,hz'⟩ : ∃ s, z ∈ closure (A.half s) := by
    rcases A.both z with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  refine ⟨s,?_⟩
  have hr : A.folded z ∈ sideRegion c T S s := by
    by_cases hb : z ∈ A.half s
    · exact (A.crop_mem h ht hs hb).mp hz
    have hn : A.folded z ∉ chartOuterTail c r :=
      fun hq => hb ((A.half_mem hz').mpr (h.inside hq))
    have hm (he : A.folded z ∈ c.chart.source) : ‖c.chart (A.folded z)‖ ≤ r :=
      le_of_not_gt fun hh => hn ⟨he,hh⟩
    cases s
    · intro he i
      have hv : |c.chart (A.folded z) i| ≤ ‖c.chart (A.folded z)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c.chart (A.folded z)) i
      exact hv.trans_lt ((hm he).trans_lt ht)
    exact fun he => (hm he).trans_lt hs
  obtain ⟨w,⟨hw,he⟩,hs'⟩ := mem_closure_iff_nhds.mp hz' _ (inter_mem
    ((isOpen_ne_fun hu continuous_const).mem_nhds hne)
    (((h.open_region ht hs s).preimage A.folded.continuous).mem_nhds hr))
  exact ⟨w,⟨hs',he⟩,hw⟩

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
