import JSPPenrose.BrayHalfTwoEndTest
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

local instance BrayHalfFoldEndMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldEndBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldEndDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldEndDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


def endChart (s : Bool) (c : SmoothCoordinateChart M) := (A.patch s).chart c

theorem end_target (s : Bool) (hc : chartOuterTail c r ⊆ U)
    (ht : ∀ x : SpatialPoint, r < ‖x‖ → x ∈ c.chart.target)
    (hx : r < ‖x‖) : x ∈ (A.endChart s c).chart.target := by
  have hh := ht x hx
  have hm : c.chart.symm x ∈ chartOuterTail c r :=
    ⟨c.chart.map_target hh,by change r < ‖c.chart (c.chart.symm x)‖; rwa [c.chart.right_inv hh]⟩
  exact (A.patch s).pull_target hh (Or.inl (hc hm))

theorem tail_eq (s : Bool) (hc : chartOuterTail c r ⊆ U) :
    chartOuterTail (A.endChart s c) r = A.slice s (chartOuterTail c r) := by
  ext z
  change ((z ∈ (A.port s).source ∧ A.port s z ∈ c.chart.source) ∧
    r < ‖c.chart (A.port s z)‖) ↔ z ∈ A.half s ∧ A.folded z ∈ chartOuterTail c r
  constructor
  · rintro ⟨⟨hz,hs⟩,hr⟩
    have ht := (A.port_side_iff hz).mpr (hc ⟨hs,hr⟩)
    refine ⟨ht,?_⟩
    rw [← A.half_port (subset_closure ht)]
    exact ⟨hs,hr⟩
  rintro ⟨hz,hs⟩
  rw [A.half_port (subset_closure hz)]
  exact ⟨⟨A.half_source (subset_closure hz),hs.1⟩,hs.2⟩

theorem end_proper (s : Bool) (hc : chartOuterTail c r ⊆ U)
    (hp : ∀ p ∉ c.chart.source, ∀ᶠ y in 𝓝 p, y ∉ chartOuterTail c r)
    (hz : z ∉ (A.endChart s c).chart.source) :
    ∀ᶠ w in 𝓝 z, w ∉ chartOuterTail (A.endChart s c) r := by
  by_cases ht : z ∈ (A.port s).source
  · have hq : A.port s z ∉ c.chart.source := fun he => hz ⟨ht,he⟩
    filter_upwards [((A.port s).continuousAt ht).eventually (hp _ hq)] with w hw hh
    exact hw ⟨hh.1.2,hh.2⟩
  have hh : z ∉ closure (A.half s) := fun he => ht (A.half_source he)
  rw [A.tail_eq s hc]
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hh] with w hw h
  exact hw (subset_closure h.1)

theorem end_portal [T2Space M] [SigmaCompactSpace M] (s : Bool) (hr : 0 < r)
    (hc : chartOuterTail c r ⊆ U)
    (hp : ∀ p ∉ c.chart.source, ∀ᶠ y in 𝓝 p, y ∉ chartOuterTail c r)
    (ht : ∀ x : SpatialPoint, r < ‖x‖ → x ∈ c.chart.target) :
    Nonempty (Portal (A.endChart s c) r) :=
  Portal.exists_of_proper hr (fun _ hx => A.end_target s hc ht hx)
    (fun _ hz => A.end_proper s hc hp hz)

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
