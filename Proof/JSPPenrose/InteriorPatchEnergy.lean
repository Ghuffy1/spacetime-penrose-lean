import JSPPenrose.InteriorConnectivity

/-! Arbitrarily small neighborhoods with connected interior in the half-space model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
theorem inner_patch (point : M) {U : Set M} (hU : U ∈ 𝓝 point) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧ neighborhood ⊆ U ∧
      IsPreconnected ((𝓡∂ 3).interior M ∩ neighborhood) := by
  let chart := extChartAt (𝓡∂ 3) point
  let coordinate := chart point
  have he : chart.symm ⁻¹' U ∈ 𝓝 coordinate := by
    apply (continuousAt_extChartAt_symm (I := 𝓡∂ 3) point).preimage_mem_nhds
    rwa [show chart.symm (chart point) = point from chart.left_inv (mem_extChartAt_source point)]
  obtain ⟨radius, hradius, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) point)
      (mem_nhdsWithin_of_mem_nhds he))
  let neighborhood := chart.source ∩ chart ⁻¹' Metric.ball coordinate radius
  let positivePatch := Metric.ball coordinate radius ∩ interior (range (𝓡∂ 3))
  have hpatchTarget : positivePatch ⊆ chart.target := by
    intro other hother
    exact (hball ⟨hother.1, interior_subset hother.2⟩).1
  have hpatchConnected : IsPreconnected positivePatch :=
    ((convex_ball coordinate radius).inter (𝓡∂ 3).convex_range.interior).isPreconnected
  have himage : chart.symm '' positivePatch = (𝓡∂ 3).interior M ∩ neighborhood := by
    apply Subset.antisymm
    · rintro imagePoint ⟨other, hother, rfl⟩
      have htarget := hpatchTarget hother
      have hsource := chart.map_target htarget
      refine ⟨?_, hsource, ?_⟩
      · change (𝓡∂ 3).IsInteriorPoint (chart.symm other)
        apply (chart_interior_iff point (chart.symm other) (by
          simpa only [chart, extChartAt_source] using hsource)).mpr
        change chart (chart.symm other) ∈ interior (range (𝓡∂ 3))
        simpa only [chart.right_inv htarget] using hother.2
      · change chart (chart.symm other) ∈ Metric.ball coordinate radius
        simpa only [chart.right_inv htarget] using hother.1
    · intro imagePoint hpoint
      have hsource := hpoint.2.1
      refine ⟨chart imagePoint, ⟨hpoint.2.2, ?_⟩, chart.left_inv hsource⟩
      apply (chart_interior_iff point imagePoint (by
        simpa only [chart, extChartAt_source] using hsource)).mp
      exact hpoint.1
  refine ⟨neighborhood, isOpen_extChartAt_preimage' (I := 𝓡∂ 3) point Metric.isOpen_ball,
    ⟨mem_extChartAt_source point, by change coordinate ∈ Metric.ball coordinate radius; exact Metric.mem_ball_self hradius⟩, ?_, ?_⟩
  · rintro y ⟨hy,hb⟩
    have hy' : chart y ∈ range (𝓡∂ 3) := ⟨_,rfl⟩
    have he' : chart.symm (chart y) ∈ U := (hball ⟨hb,hy'⟩).2
    rwa [chart.left_inv hy] at he'
  rw [← himage]
  exact hpatchConnected.image chart.symm ((continuousOn_extChartAt_symm point).mono hpatchTarget)

/-- A continuous function on the interior that vanishes off a subset and has a
strictly positive boundary limit along that subset forces it to fill the
interior near the boundary point. -/
lemma fills_inner_patch {x : M} {A : Set M} (ha : A ⊆ (𝓡∂ 3).interior M)
    (hn : (𝓝[A] x).NeBot) {f : M → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f ((𝓡∂ 3).interior M))
    (hz : ∀ y ∈ (𝓡∂ 3).interior M, y ∉ A → f y = 0) (hl : Tendsto f (𝓝[A] x) (𝓝 k)) :
    ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ 3).interior M → y ∈ A := by
  have hh := eventually_nhdsWithin_iff.mp (hl.eventually_const_lt (half_lt_self hk))
  obtain ⟨U,hU,hx,hs,hc⟩ := inner_patch x hh
  filter_upwards [hU.mem_nhds hx] with y hy hi
  by_contra he
  have hu : 𝓝[A] x ≤ 𝓟 ((𝓡∂ 3).interior M ∩ U) :=
    le_principal_iff.mpr (inter_mem (mem_of_superset self_mem_nhdsWithin ha)
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)))
  obtain ⟨z,hz',he'⟩ := hc.intermediate_value_Ico ⟨hi,hy⟩ hu
    (hf.mono inter_subset_left) hl (show k / 2 ∈ Ico (f y) k from
      ⟨(hz y hi he).trans_le (half_pos hk).le,half_lt_self hk⟩)
  have hzA : z ∈ A := by
    by_contra hn'
    exact (half_pos hk).ne ((hz z hz'.1 hn').symm.trans he')
  exact (hs hz'.2 hzA).ne he'.symm

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
