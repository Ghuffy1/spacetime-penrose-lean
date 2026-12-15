import JSPPenrose.BrayHalfFoldFace
import JSPPenrose.BrayHalfFixedLevel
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

local instance BrayHalfFoldMirrorMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldMirrorBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldMirrorDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldMirrorDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


variable {A}

theorem Face.invariant (h : A.Face K f) : A.Invariant K := by
  intro p hp
  constructor
  · intro hx
    have he := A.fixed _ (h.front hx)
    rw [A.twice _ hp] at he
    rwa [he]
  intro hx
  rwa [A.fixed _ (h.front hx)]

theorem Face.frontier (h : A.Face K f) (hz : A.folded z ∈ K) (s : Bool) :
    z ∈ frontier (A.half s) := by
  have hs : z ∈ (A.port s).source := Or.inr (A.front (h.front hz))
  exact (A.port_frontier_iff hs).mpr (h.front ((h.invariant.port hs).mpr hz))

theorem Face.fixed (h : A.Face K f) (hz : A.folded z ∈ K) :
    A.reflect z = z := A.half_fixed (h.frontier hz false)

variable [T2Space M] [CompactSpace A.Double]

theorem Face.mirror (h : A.Face K f) :
    ∃ u, Spectrum.MirrorLevel A.reflection.map (A.folded ⁻¹' K) u := by
  have hs (s : Bool) : A.folded ⁻¹' K ⊆ (A.port s).source := fun _ hz =>
    A.half_source (frontier_subset_closure (h.frontier hz s))
  have hc := h.closed.preimage A.folded.continuous
  obtain ⟨u,hu,he⟩ := extend_near hc (A.port false).open_source (hs false)
    (h.smooth.comp_contMDiffOn (A.port_smooth false))
  refine ⟨u,hc.isCompact,hu,fun z hz => ?_,fun _ hz => h.fixed hz,fun z hz => ?_,fun z hz => ?_⟩
  · exact A.port_regular (hs false hz) h.smooth
      (h.regular _ ((h.invariant.port (hs false hz)).mpr hz)) (he _ hz)
  · have hm : u =ᶠ[𝓝 (A.reflect z)] f ∘ (A.port false) := by
      rw [h.fixed hz]
      exact he _ hz
    have ht := (A.port_overlap (hs false hz) (hs true hz)).2
    have hv := h.odd _ ((h.invariant.port (hs false hz)).mpr hz)
    filter_upwards [he _ hz,(A.reflect.continuous.tendsto z).eventually hm,
      ((A.port false).continuousAt (hs false hz)).eventually hv,ht] with y hy hy' ho hh
    have hi : A.port false (A.reflect y) = A.port true y := A.port_at_reflect y true
    change u (A.reflect y) = -u y
    change A.port true y = A.R (A.port false y) at hh
    rw [hy',hy,comp_apply,comp_apply,hi,hh,ho]
  have hv := h.isolated _ ((h.invariant.port (hs false hz)).mpr hz)
  filter_upwards [he _ hz,((A.port false).continuousAt (hs false hz)).eventually hv,
    (A.port false).open_source.eventually_mem (hs false hz)] with y hy hy' hy'' hzero
  apply (h.invariant.port hy'').mp
  apply hy'
  exact hy.symm.trans hzero

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
