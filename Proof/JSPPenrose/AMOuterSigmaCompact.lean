import JSPPenrose.InteriorViscousSolutions

/-! Rellich compactness needs only sigma compactness, even for disconnected ends.
This uses the finite partition argument of FiniteAnalyticGraphEnergy, keeping
only the forward graph bound and constructing the reconstruction directly. -/
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  {data : SmoothInitialData M} {domain compact : Set M}
  {index : Type*} [Fintype index]


local instance amOuterGraphMeasurableSpace : MeasurableSpace M := borel M
local instance amOuterGraphBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.valueMap_compact_sigma [SigmaCompactSpace M]
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain)) :
    IsCompactOperator (IntrinsicH1.valueMap data hcompact) := by
  let compact := closure domain
  have hcompactSet : IsCompact compact := hcompact
  classical
  have hchoice (point : M) :
      ∃ patch : ScalarAnalyticPatchLabel data,
        ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
          ∃ hsubset : neighborhood ⊆ patch.coordinates.domain,
            ∃ coordinate : M → SpatialPoint, Measurable coordinate ∧
              (∀ other ∈ neighborhood, coordinate other = patch.coordinates.coordinate other) ∧
              ∃ measureBound : ℝ≥0∞, measureBound ≠ ⊤ ∧
                Measure.map coordinate (data.volume.restrict neighborhood) ≤
                  measureBound • (volume : Measure SpatialPoint) ∧
                ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
                  (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
                  ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
                    ∀ (domain : Set M), IsCompact (closure domain) →
                      ∀ function : smoothGenerators domain,
                        ‖analyticGeneratorComponent patch cutoff hcutoff hcompact
                          (hsubordinate.trans hsubset) function‖ ^ 2 ≤
                            forward * data.scalarH1Energy (function : M → ℝ) ∧
                        data.scalarH1Energy (localizedScalar cutoff function) ≤
                          reverse * ‖analyticGeneratorComponent patch cutoff hcutoff hcompact
                            (hsubordinate.trans hsubset) function‖ ^ 2 := by
    obtain ⟨patch, hcenter, energyRegion, henergyOpen, henergyPoint, henergySubset, henergy⟩ :=
      exists_centered_analytic_graph_energy_neighborhood data point
    have htarget : MeasurableSet patch.coordinates.target := by
      cases patch with
      | inl interiorPatch => exact isClosed_closedBall.measurableSet
      | inr boundaryPatch => exact (isClosed_closedBall.inter (𝓡∂ 3).isClosed_range).measurableSet
    have hmeasureChoice : ∃ region : Set M, IsOpen region ∧ point ∈ region ∧
        region ⊆ patch.coordinates.domain ∧
        ∃ forward reverse : ℝ≥0∞, forward ≠ ⊤ ∧ reverse ≠ ⊤ ∧
          ∀ selected ⊆ region,
            volume (patch.coordinates.coordinate '' selected) ≤ forward * data.volume selected ∧
            data.volume selected ≤ reverse * volume (patch.coordinates.coordinate '' selected) := by
      cases patch with
      | inl interiorPatch =>
          change interiorPatch.center = point at hcenter
          obtain ⟨forward, _hforward, reverse, _hreverse, region, hregion, _hsource, hcomparison⟩ :=
            data.local_volume_comparison interiorPatch.center
          let measureRegion := interior region ∩ interiorPatch.coordinates.domain
          refine ⟨measureRegion, isOpen_interior.inter interiorPatch.coordinates.domain_open, ?_,
            inter_subset_right, (forward : ℝ≥0∞) ^ (3 : ℝ), (reverse : ℝ≥0∞) ^ (3 : ℝ),
            by finiteness, by finiteness, ?_⟩
          · have hpointEq : interiorPatch.center = point := hcenter
            subst point
            exact ⟨mem_interior_iff_mem_nhds.mpr hregion,
              interiorPatch.coordinates.center_mem_domain⟩
          · intro selected hselected
            exact hcomparison selected ((hselected.trans inter_subset_left).trans interior_subset)
      | inr boundaryPatch =>
          change boundaryPatch.center.val = point at hcenter
          obtain ⟨region, hopen, hpointRegion, hsubset, forward, reverse,
              hforward, hreverse, hcomparison⟩ := boundaryPatch.exists_local_volume_comparison
          exact ⟨region, hopen, by simpa only [hcenter] using hpointRegion, hsubset,
            forward, reverse, hforward, hreverse, hcomparison⟩
    obtain ⟨measureRegion, hmeasureOpen, hmeasurePoint, _hmeasureSubset, forwardMeasure, reverseMeasure,
      hforwardMeasure, hreverseMeasure, hcomparison⟩ := hmeasureChoice
    let neighborhood := energyRegion ∩ measureRegion
    have hopen : IsOpen neighborhood := henergyOpen.inter hmeasureOpen
    have hsubset : neighborhood ⊆ patch.coordinates.domain := inter_subset_left.trans henergySubset
    obtain ⟨coordinate, _parametrization, hcoordinate, _hparametrization, hequal,
      _hinverseEqual, hdomination, _hinverseDomination⟩ :=
      patch.coordinates.exists_restricted_measure_dominations data htarget neighborhood hopen hsubset
        forwardMeasure reverseMeasure hforwardMeasure hreverseMeasure
        (fun selected hselected => hcomparison selected (hselected.trans inter_subset_right))
    refine ⟨patch, neighborhood, hopen, ⟨henergyPoint, hmeasurePoint⟩, hsubset,
      coordinate, hcoordinate, hequal, reverseMeasure, hreverseMeasure,
      hdomination.trans (by gcongr; exact Measure.restrict_le_self), ?_⟩
    intro cutoff hcutoff hcompact hsubordinate
    exact henergy cutoff hcutoff hcompact (hsubordinate.trans inter_subset_left)
  choose patch neighborhood hopen hpoint hsubset coordinate hcoordinate hequal
    measureBound hmeasureBound hdomination henergy using hchoice
  have hcover : compact ⊆ ⋃ point : M, neighborhood point := by
    intro point _
    exact mem_iUnion.mpr ⟨point, hpoint point⟩
  obtain ⟨indices, hindices⟩ := hcompactSet.elim_finite_subcover neighborhood hopen hcover
  let selectedPatch (i : indices) := patch i.val
  let selectedNeighborhood (i : indices) := neighborhood i.val
  have hselectedCover : compact ⊆ ⋃ i : indices, selectedNeighborhood i := by
    intro point hpointCompact
    obtain ⟨center, hcenterIndex, hcovered⟩ := mem_iUnion₂.mp (hindices hpointCompact)
    exact mem_iUnion.mpr ⟨⟨center, hcenterIndex⟩, hcovered⟩
  obtain ⟨partition, hsupport⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompactSet.isClosed selectedNeighborhood (fun i => hopen i.val) hselectedCover
  have hcompactSupport (i : indices) : HasCompactSupport (partition i) :=
    (selectedPatch i).isCompact_closure_domain.of_isClosed_subset (isClosed_tsupport _)
      (((hsupport i).trans (hsubset i.val)).trans subset_closure)
  choose forward reverse hforward hreverse hbound using fun i : indices =>
    henergy i.val (partition i) (partition i).contMDiff (hcompactSupport i) (hsupport i)

  let graph : smoothGenerators domain →ₗ[ℝ] FiniteChartGraph.Ambient indices :=
    analyticGeneratorGraph partition selectedPatch (fun i => (hsupport i).trans (hsubset i.val))
      hcompactSupport
  let reconstruct : FiniteChartGraph.graphClosure graph →L[ℝ] Lp ℝ 2 data.volume :=
    analyticCompletedValue partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsupport hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => measureBound i.val)
      (fun i => hmeasureBound i.val) (fun i => hdomination i.val)
  refine IntrinsicH1.isCompactOperator_valueMap_of_finite_graph data hcompact graph
    (∑ i, forward i) (Finset.sum_nonneg (fun i _ => hforward i)) ?_ reconstruct ?_ ?_
  rotate_left
  · exact analyticCompletedValue_isCompact partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsupport hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => measureBound i.val)
      (fun i => hmeasureBound i.val) (fun i => hdomination i.val)
  · intro function
    exact analyticAmbientValue_on_generator partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsupport hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => hequal i.val)
      (fun i => measureBound i.val) (fun i => hmeasureBound i.val) (fun i => hdomination i.val)
      (subset_closure (s:=domain)) function
  · intro function
    unfold graph
    rw [analyticGeneratorGraph_norm_sq_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (hbound i domain hcompact function).1)

end

end JSPPenrose.ManifoldMixedGraph
