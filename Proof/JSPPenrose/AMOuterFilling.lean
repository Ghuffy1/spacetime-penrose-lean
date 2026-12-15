import JSPPenrose.AMOuterSupportPatch
import JSPPenrose.AMOuterNeckMargin
import JSPPenrose.AMOuterClipped

/-! Maximal support excludes exterior gaps between two sufficiently flat interior caps. -/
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
variable [T2Space M]

theorem patch_fills (hx : x ∈ c.chart.target) (hm : c.metricInCoordinates data x = 1)
    (hH : supportRegion data s k H ⊆ H) (hi : c.chart.symm x ∈ interior H) :
    Fills (patch c (supportRegion data s k H)) x := by
  intro d e he
  obtain ⟨ε,hε,hw⟩ := neck_wall (c.metricInCoordinates_contDiffAt data hx) hm
    (c.tensorInCoordinates_contDiffAt data hx).continuousAt s k he
  obtain ⟨R,hR,hT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((patch_nhds (D:=H) hx).mpr (mem_interior_iff_mem_nhds.mp hi))
  let δ := min ε (min (1/4) (R/2))
  have hδ : δ ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ' : δ ≤ R/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro ρ hρ hh a b ha hb z hz h₁ h₂
  have ht : clipped x d ρ a b ⊆ patch c H :=
    fun _ hy => hT (closedBall_subset_closedBall (show 2*ρ ≤ R by linarith) hy.1)
  suffices hs : clipped x d ρ a b ⊆ patch c (supportRegion data s k H) from
    interior_mono hs (inner_clipped ha hb hz hρ h₁ h₂)
  apply patch_enlarge (data:=data) (s:=s) (k:=k) rfl hH (compact_clipped ha hb) ht
  intro y hy hn
  have hyc := (ht hy).1
  have ha' := hy.2.1.lt_of_ne fun h => hn (interior_subset (ha.inside y hy.1 h))
  have hb' := hy.2.2.1.lt_of_ne fun h => hn (interior_subset (hb.inside y hy.1 h.symm))
  have hf := caps_near ha hb (no_truncation ha hb hy hρ hδ) ha' hb'
  rcases hy.2.2.2.eq_or_lt with heq|hlt
  · obtain ⟨hv,he'⟩ := hw ρ hρ (hh.trans hδε) y hy.1 heq
      ((clipped_thin ha hb hy).trans (mul_le_mul_of_nonneg_right hδε hρ.le))
    apply boundAt_of_chart_sublevel hyc ((saddle_smooth x d).contDiffAt.of_le (by simp)) hv _ he'
    filter_upwards [hf] with u hu hs
    exact .inr ⟨u,hu (hs.trans_eq heq),rfl⟩
  · apply BoundAt.interior
    apply mem_of_superset (symm_image_nhds (S:=clipped x d ρ a b) hyc _) subset_union_right
    filter_upwards [hf,(saddle_smooth x d).continuous.continuousAt.eventually (ge_mem_nhds hlt)]
      with u hu hs using hu hs

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
