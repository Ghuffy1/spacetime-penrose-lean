import JSPPenrose.RestRadialBarrier
import JSPPenrose.SupportCollarMaximum

/-! Far coordinate spheres exclude all compact support sets of either sign at nonpositive expansion. -/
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

variable [T2Space M] {m : ℝ}

theorem RestExterior.outer_bounds (h : RestExterior data e m) :
    ∀ᶠ r : ℝ in atTop, ∀ p ∉ interior (e.outerTail r)ᶜ,
      p ∈ e.chart.source ∧ r ≤ ‖e.chart p‖ := by
  obtain ⟨R,hR,hc⟩ := e.exists_radius_core_subset_interior_compl_outerTail data h.decay
  filter_upwards [eventually_ge_atTop R] with r hr p hp
  have hs : p ∈ e.chart.source := by
    rw [e.chart_source]
    exact fun h' => hp (hc r hr h')
  refine ⟨hs,le_of_not_gt fun hh => hp (mem_interior_iff_mem_nhds.mpr ?_)⟩
  filter_upwards [(e.chart.continuousAt hs).norm.eventually_lt_const hh] with z hz
  rintro ⟨y,hy,rfl⟩
  have ht : y ∈ e.chart.target := by
    rw [e.chart_target]
    exact (hR.trans_le hr).trans hy
  rw [e.chart.right_inv ht] at hz
  exact hz.not_ge (show r < ‖y‖ from hy).le

theorem RestExterior.outer_barrier (h : RestExterior data e m) :
    ∀ᶠ r : ℝ in atTop, ∀ (W : Set M) (s k : ℝ), k ≤ 0 →
      LeafBarrier data s k W (interior (e.outerTail r)ᶜ)ᶜ := by
  obtain ⟨R,hR,ht⟩ := h.radial
  filter_upwards [eventually_ge_atTop R,h.outer_bounds] with r hr hb W s k hk
  refine ⟨fun p => ‖e.chart p‖,fun p hp =>
    (e.chart.continuousAt (hb p hp).1).norm.continuousWithinAt,?_⟩
  intro p hp
  obtain ⟨hs,hp'⟩ := hb p hp.2
  have hy := e.chart.map_source hs
  obtain ⟨hx,ha⟩ := ht _ (hr.trans hp')
  have hd : (0:ℝ) < 1/2 := by norm_num
  have hpos : 0 < ‖e.chart p‖ := (e.radius_pos.trans hR).trans_le (hr.trans hp')
  let φ := fun z => -Exterior.radial (1/2) z
  have hv : grad φ (e.chart p) ≠ 0 := by
    unfold φ
    rw [dual_grad_neg]
    exact neg_ne_zero.mpr (grad_radial_ne hd hpos)
  have hi := intrinsic_chart_leaf (c:=e.toSmoothCoordinateChart) data s hy
    (radial_smooth (1/2) hpos).neg hv
  dsimp only [AsymptoticEnd.toSmoothCoordinateChart] at hi
  rw [e.chart.left_inv hs] at hi
  refine ⟨e.source_subset_interior hs,φ ∘ e.chart,hi.1,hi.2.1,hk.trans_lt ?_,?_⟩
  · rw [hi.2.2]
    exact positive_radial_expansion hd hpos
      (e.toSmoothCoordinateChart.metricInCoordinates_posDef data hy) ha hx s
  · filter_upwards [(e.chart.continuousAt hs).norm.eventually_const_lt hpos,
      e.chart.open_source.mem_nhds hs] with q hq hs' _ hc
    have hl : ‖e.chart q‖ ≤ ‖e.chart p‖ := by
      by_cases hq' : q ∈ interior (e.outerTail r)ᶜ
      · refine le_trans (le_of_not_gt ?_) hp'
        exact fun hu => interior_subset hq' ⟨e.chart q,hu,e.chart.left_inv hs'⟩
      exact hc hq'
    exact neg_le_neg (Real.rpow_le_rpow_of_nonpos hq hl (neg_nonpos.mpr hd.le))

theorem RestExterior.confinement (h : RestExterior data e m) :
    ∀ᶠ r : ℝ in atTop, ∀ (s k : ℝ), k ≤ 0 → ∀ D : Set M, IsCompact D →
      ExpansionBound data s k D → D ⊆ interior (e.outerTail r)ᶜ := by
  filter_upwards [h.outer_barrier] with r hr s k hk D hc hd
  have hi := (hr D s k hk).excludes hd (Subset.refl _)
    (hc.inter_right isOpen_interior.isClosed_compl)
  exact fun _ hp => not_not.mp (Set.disjoint_left.mp hi hp)

end JSPPenrose.FixedProfileJet.ExhaustionData
