import JSPPenrose.SeamEquation

/-! The reflected closure lies on the other side of a regular local defining function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {W : Set M} {q : M}


namespace SheetStrip
variable (D : MirrorCollar altered U) {z : D.Double}
variable [T2Space M] [CompactSpace S]

include L in
theorem reflective_side (h : ExteriorSide U F) : ReflectiveSide D.reflection (D.half false) := by
  refine ⟨D.half_open false,fun _ hp => D.half_fixed hp,?_⟩
  intro p hp
  obtain ⟨hx,he⟩ := (L.lifted_frontier D h).mp hp
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (D.all_inside p)
  have hy := c.chart.map_source hc
  obtain ⟨hf,hg,hz⟩ := seam_equation (L.lifted_forward D) (L.lifted_back D) hx he hc
  refine ⟨c,_,hy,c.chart.left_inv hc,_,hf,hg,hz,?_⟩
  have hq : c.chart.symm (c.chart p) ∈ (L.lifted D).source := by
    rw [c.chart.left_inv hc]; exact hx
  filter_upwards [(c.chart.continuousAt_symm hy).eventually
    ((L.lifted D).open_source.eventually_mem hq)] with y ht
  refine ⟨fun hw => sub_nonpos.mpr ((L.lifted_closure D ht).mp hw),?_⟩
  intro hw
  apply sub_nonneg.mpr
  apply le_of_not_gt
  intro hn
  have hu := (D.half_flip _ false).mpr ((L.lifted_side D ht).mpr hn)
  rw [← D.half_other false] at hu
  exact hu hw

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
