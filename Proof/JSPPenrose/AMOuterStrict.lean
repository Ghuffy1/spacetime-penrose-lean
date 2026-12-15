import JSPPenrose.AMOuterDilation

/-! Strict expansion inequalities give actual open separation of the weak support regions. -/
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


variable [T2Space M]

theorem within_support (hR : 0 < R) (hc : closedBall a (2*R) ⊆ onChart c Z)
    (hd : IsClosed D) (hz : D ⊆ Z) (hb : ExpansionBound data s l D) (hl : l < k) :
    ∃ d > (0:ℝ), Within (core c a R D) (SupportGap.weight a R) d
      (onChart c (supportRegion data s k Z)) := by
  have hc' : closedBall a R ⊆ c.chart.target :=
    (closedBall_subset_closedBall (by linarith : R ≤ 2*R)).trans (hc.trans inter_subset_left)
  obtain ⟨δ,hδ,ht⟩ := all_transfers data c s l k a R hl hR (hc.trans inter_subset_left)
  let d := min δ (R/R^4)
  have hd' : 0 < d := lt_min hδ (by positivity)
  have h₀ : d * R^4 ≤ R := (le_div_iff₀ (by positivity : 0<R^4)).mp (min_le_right _ _)
  have hr : Within (core c a R D) (SupportGap.weight a R) d (closedBall a (2*R)) :=
    weight_room inter_subset_left h₀ hd'.le
  let L := dilate (core c a R D) (SupportGap.weight a R) d
  have hL : IsCompact L := dilate_compact (core_compact hc' hd) weight_continuous
    (isCompact_closedBall _ _) hr
  have hLc : L ⊆ onChart c Z := by
    rintro y ⟨x,hx,hy⟩
    exact hc (hr x hx hy)
  have hu : ExpansionBound data s k (D ∪ c.chart.symm '' L) :=
    dilate_expansion hb hl.le hc' hd' (ht d ⟨hd',min_le_left _ _⟩)
      (fun x hx y hy => (hc (hr x hx hy)).1)
  have hU := hu.subset_region
    (hd.union (hL.image_of_continuousOn (c.chart.continuousOn_symm.mono
      (hLc.trans inter_subset_left))).isClosed)
    (union_subset hz (image_subset_iff.mpr (fun _ hy => (hLc hy).2)))
  exact ⟨d,hd',fun x hx y hy => ⟨(hc (hr x hx hy)).1,hU (.inr ⟨y,⟨x,hx,hy⟩,rfl⟩)⟩⟩

theorem strict_inside (hl : l < k) (hd : IsClosed D) (hb : ExpansionBound data s l D)
    (hz : D ⊆ interior Z) (hi : frontier D ⊆ (𝓡∂ 3).interior M) :
    D ⊆ interior (supportRegion data s k Z) := by
  intro p hp
  by_cases hn : p ∈ interior D
  · exact interior_mono ((hb.mono_level hl.le).subset_region hd (hz.trans interior_subset)) hn
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source :=
    mem_interiorSmoothCoordinateChart_source (hi (show p ∈ frontier D from ⟨subset_closure hp,hn⟩))
  have he : c.chart p ∈ onChart c (interior Z) :=
    ⟨c.chart.map_source hc,show c.chart.symm (c.chart p) ∈ interior Z by
      rw [c.chart.left_inv hc]; exact hz hp⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((onChart_open _ isOpen_interior).mem_nhds he)
  let R := r/2
  have hR : 0 < R := half_pos hr
  have ha : closedBall (c.chart p) (2*R) ⊆ onChart c Z := by
    rw [show 2*R=r by unfold R; ring]
    exact fun _ hw => ⟨(hr' hw).1,interior_subset (s:=Z) (hr' hw).2⟩
  obtain ⟨d,hpos,hw⟩ := within_support hR ha hd (hz.trans interior_subset) hb hl
  have hm : c.chart p ∈ core c (c.chart p) R D :=
    ⟨mem_closedBall_self hR.le,show c.chart.symm (c.chart p) ∈ D by
      rw [c.chart.left_inv hc]; exact hp⟩
  have hwr : 0 < SupportGap.weight (c.chart p) R (c.chart p) := by
    simp only [SupportGap.weight,sub_self,norm_zero]
    norm_num
    positivity
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [c.chart.open_source.mem_nhds hc,
    (c.chart.continuousAt hc).preimage_mem_nhds
      (closedBall_mem_nhds (c.chart p) (mul_pos hpos hwr))] with q hq hq'
  have hq'' : c.chart.symm (c.chart q) ∈ supportRegion data s k Z := (hw _ hm hq').2
  rwa [c.chart.left_inv hq] at hq''

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
