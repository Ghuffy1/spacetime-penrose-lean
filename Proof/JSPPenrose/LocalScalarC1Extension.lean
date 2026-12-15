module

public import JSPPenrose.CoordinateHalfSpaceC1Extension
public import JSPPenrose.ArtificialSphereNeighborhood
public import JSPPenrose.ClosedTruncationUniqueMDiff

/-! Local C1 extensions of a scalar prescribed on a compact truncation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_local_C1_extension_of_contMDiffAt
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function point) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      ∃ extension : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension neighborhood ∧
          EqOn extension function neighborhood := by
  have hwithin : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function univ point :=
    hfunction.contMDiffWithinAt
  obtain ⟨neighborhood, hopen, hpoint, hlocal⟩ :=
    hwithin.contMDiffOn' le_rfl (by norm_num)
  exact ⟨neighborhood, hopen, hpoint, function, hlocal.mono (fun _ hy => ⟨Set.subset_insert _ _ (Set.mem_univ _),hy⟩),
    fun _ _ => rfl⟩

theorem exists_local_C1_extension_of_flat_chart
    (chart : SmoothCoordinateChart M) (region : Set M)
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0)
    {function : M → ℝ} (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function region)
    {point : M} (hpoint : point ∈ chart.chart.source ∩ region) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      ∃ extension : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension neighborhood ∧
          EqOn extension function (neighborhood ∩ region) := by
  let scalar := function ∘ chart.chart.symm
  have hmaps : MapsTo chart.chart.symm
      (chart.chart.target ∩ range (𝓡∂ 3)) region := by
    intro coordinate hcoordinate
    apply (hside _ (chart.chart.map_target hcoordinate.1)).mpr
    rw [chart.chart.right_inv hcoordinate.1]
    simpa only [range_modelWithCornersEuclideanHalfSpace, Set.mem_setOf_eq] using hcoordinate.2
  have hscalar : ContDiffOn ℝ 1 scalar (chart.chart.target ∩ range (𝓡∂ 3)) :=
    (hfunction.comp ((chart.inverse_smooth.of_le (by simp)).mono inter_subset_left) hmaps).contDiffOn
  have hcoordinate : chart.chart point ∈ chart.chart.target ∩ range (𝓡∂ 3) := by
    refine ⟨chart.chart.map_source hpoint.1, ?_⟩
    simpa only [range_modelWithCornersEuclideanHalfSpace, Set.mem_setOf_eq] using (hside point hpoint.1).mp hpoint.2
  obtain ⟨extension, hextension, hagree⟩ :=
    exists_coordinate_halfspace_C1_extension chart.chart.open_target hscalar hcoordinate
  let neighborhood := chart.chart.source
  have hopen : IsOpen neighborhood := chart.chart.open_source
  let representative := extension ∘ chart.chart
  have hrepresentative : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative neighborhood :=
    hextension.contMDiff.comp_contMDiffOn (chart.chart_smooth.of_le (by simp))
  have hchartTendsto : Tendsto chart.chart (𝓝[region] point)
      (𝓝[range (𝓡∂ 3)] chart.chart point) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(chart.chart.continuousOn.continuousAt (hopen.mem_nhds hpoint.1)).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hpoint.1)]
      with other hregion hsource
    simpa only [range_modelWithCornersEuclideanHalfSpace, Set.mem_setOf_eq] using (hside other hsource).mp hregion
  have hequal : representative =ᶠ[𝓝[region] point] function := by
    filter_upwards [hchartTendsto.eventually hagree,
      mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hpoint.1)] with other hvalue hsource
    simpa only [representative, scalar, Function.comp_apply, chart.chart.left_inv hsource] using hvalue
  obtain ⟨smaller, hsmaller, hmember, hsmall⟩ := mem_nhdsWithin.mp hequal
  refine ⟨smaller ∩ neighborhood, hsmaller.inter hopen, ⟨hmember, hpoint.1⟩,
    representative, hrepresentative.mono inter_subset_right, ?_⟩
  intro other hother
  exact hsmall ⟨hother.1.1, hother.2⟩

theorem AsymptoticEnd.exists_local_C1_extension_on_truncation
    (endChart : AsymptoticEnd M) {radius : ℝ} (hlarge : endChart.radius < radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ)
    {function : M → ℝ}
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function (endChart.outerTail radius)ᶜ)
    {point : M} (hpoint : point ∈ (endChart.outerTail radius)ᶜ) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      ∃ extension : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 extension neighborhood ∧
          EqOn extension function (neighborhood ∩ (endChart.outerTail radius)ᶜ) := by
  obtain hinside | ⟨hsource, hsphere⟩ :=
    (endChart.mem_compl_outerTail_iff_interior_or_sphere hlarge.le hcore point).mp hpoint
  · obtain ⟨neighborhood, hopen, hmember, extension, hregularity, hagree⟩ :=
      exists_local_C1_extension_of_contMDiffAt
        ((hfunction point hpoint).contMDiffAt (mem_interior_iff_mem_nhds.mp hinside))
    exact ⟨neighborhood, hopen, hmember, extension, hregularity, hagree.mono inter_subset_left⟩
  · obtain ⟨chart, coordinateRadius, hcoordinateRadius, hcenter, hzero,
        htarget, hchartSource, hside, _⟩ :=
      ArtificialSphereCoordinates.exists_smooth_artificial_sphere_chart endChart radius hlarge
        (endChart.chart point) hsphere
    have hsourcePoint : point ∈ chart.chart.source := by
      simpa only [endChart.chart.left_inv hsource] using hcenter
    have hclosure := endChart.closure_interior_compl_outerTail hlarge.le hcore
    have hsideClosed : ∀ other ∈ chart.chart.source,
        other ∈ (endChart.outerTail radius)ᶜ ↔ 0 ≤ chart.chart other 0 := by
      intro other hother
      rw [← hclosure]
      exact ManifoldMixedGraph.ArtificialDirichlet.sphere_chart_closure_iff
        chart _ hside hother
    exact exists_local_C1_extension_of_flat_chart chart _ hsideClosed hfunction ⟨hsourcePoint, hpoint⟩

end

end JSPPenrose
