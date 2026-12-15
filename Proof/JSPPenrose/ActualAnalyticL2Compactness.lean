module

public import JSPPenrose.AnalyticGraphReconstruction
public import JSPPenrose.LocalChartMeasureDomination

/-!
Actual interior and boundary charts admit measurable coordinates with
finite volume domination near their centers. A finite partition inside
those neighborhoods supplies the reconstructed compact L2 value map on
the closure of the actual smooth generator graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance actualAnalyticCompactnessMeasurableSpace : MeasurableSpace M := borel M
local instance actualAnalyticCompactnessBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_centered_analytic_coordinate_domination
    (data : SmoothInitialData M) (point : M) :
    ∃ patch : ScalarAnalyticPatchLabel data, patch.coordinates.center = point ∧
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        neighborhood ⊆ patch.coordinates.domain ∧
        ∃ coordinate : M → SpatialPoint, Measurable coordinate ∧
          (∀ other ∈ neighborhood, coordinate other = patch.coordinates.coordinate other) ∧
          ∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧
            Measure.map coordinate (data.volume.restrict neighborhood) ≤
              bound • (volume : Measure SpatialPoint) := by
  obtain ⟨patch, hcenter⟩ := ScalarAnalyticPatchLabel.exists_centered data point
  refine ⟨patch, hcenter, ?_⟩
  cases patch with
  | inl interiorPatch =>
      change interiorPatch.center = point at hcenter
      obtain ⟨region, hopen, hregionCenter, _hsource, forward, inverseBound,
          _hforward, hinverseBound, coordinate, _parametrization, hcoordinate,
          _hparametrization, hcoordinateEqual, _hinverseEqual, hmap, _hinverseMap⟩ :=
        data.exists_local_chart_measure_dominations interiorPatch.center
      let neighborhood := region ∩ interiorPatch.coordinates.domain
      have hsubset : neighborhood ⊆ region := inter_subset_left
      refine ⟨neighborhood, hopen.inter interiorPatch.coordinates.domain_open, ?_,
        inter_subset_right, coordinate, hcoordinate, ?_, inverseBound, hinverseBound, ?_⟩
      · have hpoint : point = interiorPatch.center := hcenter.symm
        subst point
        exact ⟨hregionCenter, interiorPatch.coordinates.center_mem_domain⟩
      · intro other hother
        exact hcoordinateEqual other hother.1
      · exact (Measure.map_mono (Measure.restrict_mono_set data.volume hsubset) hcoordinate).trans
          (hmap.trans (by gcongr; exact Measure.restrict_le_self))
  | inr boundaryPatch =>
      change boundaryPatch.center.val = point at hcenter
      obtain ⟨neighborhood, hopen, hneighborhoodCenter, hsubset, forward, inverseBound,
          _hforward, hinverseBound, coordinate, _parametrization, hcoordinate,
          _hparametrization, hcoordinateEqual, _hinverseEqual, hmap, _hinverseMap⟩ :=
        boundaryPatch.exists_local_measure_dominations
      refine ⟨neighborhood, hopen, ?_, hsubset, coordinate, hcoordinate,
        hcoordinateEqual, inverseBound, hinverseBound, ?_⟩
      · simpa only [hcenter] using hneighborhoodCenter
      · exact hmap.trans (by gcongr; exact Measure.restrict_le_self)

theorem exists_actual_analytic_L2_compactness
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (compact : Set M) (hcompactSet : IsCompact compact) :
    ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
      ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M compact,
        ∃ neighborhood : indices → Set M,
          ∃ hopen : ∀ i, IsOpen (neighborhood i),
            ∃ hsubset : ∀ i, neighborhood i ⊆ (patch i).coordinates.domain,
              ∃ hsupport : ∀ i, tsupport (partition i) ⊆ neighborhood i,
                ∃ hcompact : ∀ i, HasCompactSupport (partition i),
                  ∃ coordinate : indices → M → SpatialPoint,
                    ∃ hcoordinate : ∀ i, Measurable (coordinate i),
                      ∃ hequal : ∀ i point, point ∈ neighborhood i →
                        coordinate i point = (patch i).coordinates.coordinate point,
                        ∃ bound : indices → ℝ≥0∞, ∃ hbound : ∀ i, bound i ≠ ⊤,
                          ∃ hdomination : ∀ i,
                            Measure.map (coordinate i) (data.volume.restrict (neighborhood i)) ≤
                              bound i • (volume : Measure SpatialPoint),
                            IsCompactOperator (analyticCompletedValue partition patch neighborhood
                              (fun i => (hopen i).measurableSet) hsubset hsupport hcompact
                              coordinate hcoordinate bound hbound hdomination (domain := compact)) ∧
                            ∀ function : smoothGenerators compact,
                              (analyticAmbientValue data.volume neighborhood
                                (fun i => (hopen i).measurableSet) coordinate hcoordinate bound hbound
                                hdomination (analyticGeneratorGraph partition patch
                                  (fun i => (hsupport i).trans (hsubset i)) hcompact function) : M → ℝ)
                                =ᵐ[data.volume] (function : M → ℝ) := by
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  classical
  choose patch hcenter neighborhood hopen hpoint hsubset coordinate hcoordinate hequal
    bound hbound hdomination using exists_centered_analytic_coordinate_domination data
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
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompactSet.isClosed selectedNeighborhood (fun i => hopen i.val) hselectedCover
  have hcompactSupport (i : indices) : HasCompactSupport (partition i) :=
    (selectedPatch i).isCompact_closure_domain.of_isClosed_subset (isClosed_tsupport _)
      (((hsubordinate i).trans (hsubset i.val)).trans subset_closure)
  refine ⟨indices, selectedPatch, partition, selectedNeighborhood, (fun i => hopen i.val),
    (fun i => hsubset i.val), hsubordinate, hcompactSupport, (fun i => coordinate i.val),
    (fun i => hcoordinate i.val), (fun i => hequal i.val), (fun i => bound i.val),
    (fun i => hbound i.val), (fun i => hdomination i.val), ?_, ?_⟩
  · exact analyticCompletedValue_isCompact partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsubordinate hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => bound i.val)
      (fun i => hbound i.val) (fun i => hdomination i.val)
  · intro function
    exact analyticAmbientValue_on_generator partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsubordinate hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => hequal i.val)
      (fun i => bound i.val) (fun i => hbound i.val) (fun i => hdomination i.val) subset_rfl function

end

end JSPPenrose.ManifoldMixedGraph
