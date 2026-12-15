import JSPPenrose.AMOuterSheetTransfer
import JSPPenrose.AMOuterAtlasBridge
import JSPPenrose.AMOuterNoTouch
import JSPPenrose.AMOuterFilling

/-! A maximal weak support region at a free level has a smooth regular boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open JSPPenrose.AMOuter.Curvature.Sheets
variable {H : Set M} {S : Set SpatialPoint} {z : SpatialPoint}
open JSPPenrose.AMOuter
variable [T2Space M] [SigmaCompactSpace M] {I O : Set M}

/-- Local sheets for arbitrary metric and second fundamental form. The level
and the sign multiplying the tangential tensor trace may have either sign. -/
theorem Room.sheet (h : Room data s l k I O H) (hf : FreeLevel data s k) :
    SingleSheet (supportRegion data s k H) := by
  obtain ⟨P⟩ := h.approximate
  intro p hp
  have hb := P.in_band hp
  obtain ⟨c,x,hx,he,hm⟩ := Chart.chart_at_point data (h.free (interior_subset hb))
  subst p
  have hd := supportRegion_closed data s k H
  have hi := h.wall.trans (interior_subset.trans h.fits)
  have hz := patch_fills hx hm (hi.trans interior_subset) (hi (hd.frontier_subset hp))
  obtain ⟨R,C,hA⟩ := P.atlas hx hb hm
  obtain ⟨w,hw,hr,hs⟩ := exists_sheet ((patch_frontier hx hd).mpr hp)
    (P.slices_inside c) (P.slices_disjoint c) hz (P.accumulates hf hx) hA.capture
  exact patch_sheet data hx hd hw hr hs

open SmoothWindow

/-- A global smooth regular sublevel defining the entire maximal support
region. This includes the boundaryless compact case. -/
theorem Room.cut (h : Room data s l k I O H) (hf : FreeLevel data s k) :
    ∃ f : M → ℝ, Cut f ∧ body f = supportRegion data s k H := by
  have hi := (h.shell h.gap.le le_rfl).front (h.compact le_rfl)
  exact exists_cut (h.compact le_rfl) hi ((h.sheet hf).orient data (h.regular_closed hf) hi)

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
