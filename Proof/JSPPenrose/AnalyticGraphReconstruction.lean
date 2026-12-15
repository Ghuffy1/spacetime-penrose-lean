module

public import JSPPenrose.ChartL2Reconstruction
public import JSPPenrose.AnalyticGeneratorGraph

/-!
The actual finite analytic generator graph has a bounded global L2 value
map. Each summand is a measure-controlled coordinate pullback followed
by extension by zero. The map recovers every smooth generator and is
compact on the completed graph by the proved fixed-support Rellich
theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {domain compact : Set M} {data : SmoothInitialData M}
  {index : Type*} [Fintype index]

local instance analyticReconstructionMeasurableSpace : MeasurableSpace M := borel M
local instance analyticReconstructionBorelSpace : BorelSpace M := ⟨rfl⟩

def analyticGraphValueProjection (i : index) :
    FiniteChartGraph.Ambient index →L[ℝ] EucL2 3 :=
  (EllipticPdes.Regularity.extendL2 MeasurableSet.univ).toContinuousLinearMap.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D (univ : Set SpatialPoint)) 0).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : index => H1amb (univ : Set SpatialPoint)) i))

theorem analyticGraphValueProjection_ae (vector : FiniteChartGraph.Ambient index) (i : index) :
    (analyticGraphValueProjection i vector : SpatialPoint → ℝ) =ᵐ[volume]
      (vector i 0 : SpatialPoint → ℝ) := by
  simpa only [analyticGraphValueProjection, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    LinearIsometry.coe_toContinuousLinearMap, indicator_univ] using
    EllipticPdes.Regularity.coeFn_extendL2 MeasurableSet.univ (vector i 0)

def analyticAmbientValue
    (measure : Measure M) (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (measure.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint)) :
    FiniteChartGraph.Ambient index →L[ℝ] Lp ℝ 2 measure :=
  ∑ i, (chartValueReconstruction measure (region i) (hregion i) (coordinate i)
    (hcoordinate i) (bound i) (hbound i) (hdomination i)).comp (analyticGraphValueProjection i)

theorem analyticAmbientValue_decomposition
    (measure : Measure M) (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (measure.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint))
    (vector : FiniteChartGraph.Ambient index) :
    analyticAmbientValue measure region hregion coordinate hcoordinate bound hbound hdomination vector =
      ∑ i, chartValueReconstruction measure (region i) (hregion i) (coordinate i)
        (hcoordinate i) (bound i) (hbound i) (hdomination i)
        (EllipticPdes.Regularity.extendL2 MeasurableSet.univ (vector i 0)) := by
  simp only [analyticAmbientValue, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    analyticGraphValueProjection, PiLp.proj_apply, LinearIsometry.coe_toContinuousLinearMap]

variable [T2Space M]

theorem analyticReconstructionPiece_on_generator
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (hregionSubset : ∀ i, region i ⊆ (patch i).coordinates.domain)
    (hsupport : ∀ i, tsupport (partition i) ⊆ region i)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (hcoordinateEqual : ∀ i point, point ∈ region i →
      coordinate i point = (patch i).coordinates.coordinate point)
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (data.volume.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint))
    (function : smoothGenerators domain) (i : index) :
    (chartValueReconstruction data.volume (region i) (hregion i) (coordinate i)
      (hcoordinate i) (bound i) (hbound i) (hdomination i)
      (analyticGraphValueProjection i
        (analyticGeneratorGraph partition patch
          (fun i => (hsupport i).trans (hregionSubset i)) hcompact function)) : M → ℝ)
      =ᵐ[data.volume] (localizedGenerator partition i function : M → ℝ) := by
  let graph := analyticGeneratorGraph partition patch
    (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain)
  have hrepresentative : (analyticGraphValueProjection i (graph function) : SpatialPoint → ℝ)
      =ᵐ[volume] analyticGeneratorValue (patch i) (partition i) function := by
    have hvalue := analyticGeneratorGraph_value_ae partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact function i
    have hvalueVolume : (graph function i 0 : SpatialPoint → ℝ) =ᵐ[volume]
        analyticGeneratorValue (patch i) (partition i) function := by
      simpa only [Measure.restrict_univ] using hvalue
    exact (analyticGraphValueProjection_ae (graph function) i).trans hvalueVolume
  apply chartValueReconstruction_actual_scalar data.volume (region i) (hregion i)
    (coordinate i) (hcoordinate i) (bound i) (hbound i) (hdomination i)
    (analyticGraphValueProjection i (graph function))
    (analyticGeneratorValue (patch i) (partition i) function) hrepresentative
    (localizedGenerator partition i function : M → ℝ)
  · intro point hpoint
    rw [hcoordinateEqual i point hpoint]
    exact analyticGeneratorValue_coordinate (patch i) (partition i) function (hregionSubset i hpoint)
  · intro point houtside
    have hzero : partition i point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => houtside (hsupport i h))
    change partition i point * (function : M → ℝ) point = 0
    rw [hzero, zero_mul]

theorem analyticAmbientValue_on_generator
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (hregionSubset : ∀ i, region i ⊆ (patch i).coordinates.domain)
    (hsupport : ∀ i, tsupport (partition i) ⊆ region i)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (hcoordinateEqual : ∀ i point, point ∈ region i →
      coordinate i point = (patch i).coordinates.coordinate point)
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (data.volume.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint))
    (hdomain : domain ⊆ compact) (function : smoothGenerators domain) :
    (analyticAmbientValue data.volume region hregion coordinate hcoordinate bound hbound hdomination
      (analyticGeneratorGraph partition patch
        (fun i => (hsupport i).trans (hregionSubset i)) hcompact function) : M → ℝ)
      =ᵐ[data.volume] (function : M → ℝ) := by
  rw [analyticAmbientValue_decomposition]
  have hterms := ae_all_iff.mpr (fun i => analyticReconstructionPiece_on_generator
    partition patch region hregion hregionSubset hsupport hcompact coordinate hcoordinate
    hcoordinateEqual bound hbound hdomination function i)
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i =>
    chartValueReconstruction data.volume (region i) (hregion i) (coordinate i)
      (hcoordinate i) (bound i) (hbound i) (hdomination i)
      (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
        (analyticGeneratorGraph partition patch
          (fun i => (hsupport i).trans (hregionSubset i)) hcompact function i 0)))
  filter_upwards [hterms, hsum] with point htermsPoint hsumPoint
  rw [hsumPoint]
  calc
    _ = ∑ i, (localizedGenerator partition i function : M → ℝ) point := by
      apply Finset.sum_congr rfl
      intro i _
      exact htermsPoint i
    _ = (function : M → ℝ) point := by
      have hsumFunctions := congrFun (sum_localizedGenerator partition hdomain function) point
      simpa only [Finset.sum_apply] using hsumFunctions

def analyticCompletedValue
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (hregionSubset : ∀ i, region i ⊆ (patch i).coordinates.domain)
    (hsupport : ∀ i, tsupport (partition i) ⊆ region i)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (data.volume.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint)) :
    FiniteChartGraph.graphClosure (analyticGeneratorGraph partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain)) →L[ℝ]
        Lp ℝ 2 data.volume :=
  (analyticAmbientValue data.volume region hregion coordinate hcoordinate bound hbound hdomination).comp
    (FiniteChartGraph.graphClosure (analyticGeneratorGraph partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact)).subtypeL

theorem analyticCompletedValue_isCompact
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (hregionSubset : ∀ i, region i ⊆ (patch i).coordinates.domain)
    (hsupport : ∀ i, tsupport (partition i) ⊆ region i)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (data.volume.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint)) :
    IsCompactOperator (analyticCompletedValue partition patch region hregion hregionSubset
      hsupport hcompact coordinate hcoordinate bound hbound hdomination (domain := domain)) := by
  let graph := analyticGeneratorGraph partition patch
    (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain)
  obtain ⟨radius, _hpositive, hfixedSupport⟩ := analyticGeneratorGraph_fixed_support
    partition patch (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain)
  exact FiniteChartGraph.compact_valueMap_from_generators graph
    (fun function i => analyticGeneratorGraph_mem_W12 partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact function i)
    (analyticAmbientValue data.volume region hregion coordinate hcoordinate bound hbound hdomination)
    (fun i => chartValueReconstruction data.volume (region i) (hregion i) (coordinate i)
      (hcoordinate i) (bound i) (hbound i) (hdomination i)) radius hfixedSupport
    (fun function => analyticAmbientValue_decomposition data.volume region hregion coordinate
      hcoordinate bound hbound hdomination (graph function))

theorem analyticCompletedValue_decomposition
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (hregionSubset : ∀ i, region i ⊆ (patch i).coordinates.domain)
    (hsupport : ∀ i, tsupport (partition i) ⊆ region i)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (data.volume.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint))
    (vector : FiniteChartGraph.graphClosure (analyticGeneratorGraph partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain))) :
    analyticCompletedValue partition patch region hregion hregionSubset hsupport hcompact
      coordinate hcoordinate bound hbound hdomination vector =
      ∑ i, chartValueReconstruction data.volume (region i) (hregion i) (coordinate i)
        (hcoordinate i) (bound i) (hbound i) (hdomination i)
        (EllipticPdes.Regularity.extendL2 MeasurableSet.univ
          (((vector : FiniteChartGraph.Ambient index) i) 0)) :=
  analyticAmbientValue_decomposition data.volume region hregion coordinate hcoordinate bound hbound
    hdomination vector.val

theorem analyticCompletedValue_tendsto
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (region : index → Set M) (hregion : ∀ i, MeasurableSet (region i))
    (hregionSubset : ∀ i, region i ⊆ (patch i).coordinates.domain)
    (hsupport : ∀ i, tsupport (partition i) ⊆ region i)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (coordinate : index → M → SpatialPoint) (hcoordinate : ∀ i, Measurable (coordinate i))
    (bound : index → ℝ≥0∞) (hbound : ∀ i, bound i ≠ ⊤)
    (hdomination : ∀ i, Measure.map (coordinate i) (data.volume.restrict (region i)) ≤
      bound i • (volume : Measure SpatialPoint))
    {parameter : Type*} {filter : Filter parameter}
    {sequence : parameter → FiniteChartGraph.graphClosure (analyticGeneratorGraph partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain))}
    {limit : FiniteChartGraph.graphClosure (analyticGeneratorGraph partition patch
      (fun i => (hsupport i).trans (hregionSubset i)) hcompact (domain := domain))}
    (hlimit : Tendsto sequence filter (𝓝 limit)) :
    Tendsto (fun n => analyticCompletedValue partition patch region hregion hregionSubset
      hsupport hcompact coordinate hcoordinate bound hbound hdomination (sequence n)) filter
      (𝓝 (analyticCompletedValue partition patch region hregion hregionSubset hsupport hcompact
        coordinate hcoordinate bound hbound hdomination limit)) :=
  (analyticCompletedValue partition patch region hregion hregionSubset hsupport hcompact
    coordinate hcoordinate bound hbound hdomination).continuous.continuousAt.tendsto.comp hlimit

end

end JSPPenrose.ManifoldMixedGraph
