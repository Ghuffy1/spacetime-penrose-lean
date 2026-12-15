import JSPPenrose.SeamSurface
import JSPPenrose.SeamSeparation
import JSPPenrose.PreparedTwins

/-! The open half at the first end has a smooth separating fixed frontier. -/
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
theorem smooth_seam [IsManifold (𝓡 2) ∞ S] (h : ExteriorSide U F)
    {endChart : AsymptoticEnd M} (hr : endChart.radius ≤ r) (ht : endChart.outerTail r ⊆ U) :
    ∃ T : ClosedSurface D.Double, SmoothHalf D.reflection (D.half false) T (D.twin hr false) ∧
      Nonempty (T.carrier ≃ₘ⟮𝓡 2,𝓡 2⟯ S) := by
  obtain ⟨T,he,hT⟩ := L.seam_surface D h
  refine ⟨T,⟨L.reflective_side D h,he,?_,D.half_connected false,
    fun _ hz => D.half_disjoint hz,fun z => D.half_split z false,
    r,fun _ hy => D.twin_tail hr ht false hy⟩,hT⟩
  rw [← he]
  exact D.half_frontier_nonempty false

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
