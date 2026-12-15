import JSPPenrose.RestBoundaryNeighborhood
import JSPPenrose.RestSearchWall

/-! Small compact barriers around one assigned portion of the original boundary, inside any prescribed neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {m : ℝ} [T2Space M]

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
  {σ : HorizonSign} {a : ℝ} {U A H K : Set M}

theorem BoundaryHeight.wall (h : BoundaryHeight data f)
    (hl : ∀ p ∈ assigned σ B, lev data σ f p < -a)
    (hu : IsOpen U) (hb : assigned σ B ⊆ U) :
    ∃ L : Set M, IsCompact L ∧ L ⊆ U ∧ assigned σ B ⊆ interior L ∧
      SearchWall data σ.factor (-a) L := by
  obtain ⟨T,t,ht,hT,hi,hs,hv,hr⟩ := h.neighborhood hl hu hb
  let L := T ∩ {z | f z ≤ t}
  have hc : IsCompact L := hT.inter_right (isClosed_le h.smooth.continuous continuous_const)
  have hm (z : M) (hz : z ∈ interior T) (hf : f z < t) : z ∈ interior L := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hz,
      h.smooth.continuous.continuousAt.eventually_lt_const hf] with q hq hq'
    exact ⟨interior_subset hq,hq'.le⟩
  refine ⟨L,hc,inter_subset_left.trans hi,?_,?_⟩
  · intro p hp
    apply hm p (hs hp)
    obtain ⟨z,_,rfl⟩ := hp
    rwa [h.vanish]
  intro p hp
  have hz : p ∈ L := hc.isClosed.closure_eq ▸ hp.1
  have ht' := hr p hz.1 hz.2
  have he : f p = t := (show f p ≤ t from hz.2).eq_of_not_lt (fun h' => hp.2 (hm p ht' h'))
  refine ⟨?_,f,(h.smooth p).of_le (by norm_num),(hv p hz.1).1,?_,?_,(hv p hz.1).2.le⟩
  · apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    intro h'
    exact ht.ne ((h.vanish ⟨p,h'⟩).symm.trans he)
  · filter_upwards [isOpen_interior.mem_nhds ht'] with z hz' hh
    exact ⟨interior_subset hz',hh.trans_eq he⟩
  · filter_upwards [isOpen_interior.mem_nhds ht'] with z hz' hh
    exact hm z hz' (hh.trans_eq he)

end JSPPenrose.FixedProfileJet.ExhaustionData
