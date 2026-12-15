module

public import JSPPenrose.LocalCoordinateVolumeFormula

/-!
Intrinsic almost-everywhere equality pulls back to Lebesgue
almost-everywhere equality in an interior chart. The measurable embedding
of the chart source handles arbitrary representatives, and the actual
positive metric density removes the coordinate-volume weight.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal

namespace JSPPenrose.SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance coordinateRepresentativeAEMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateRepresentativeAEBorelSpace : BorelSpace M := ⟨rfl⟩

theorem intrinsic_ae_eq_in_coordinates
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {domain : Set M} (hdomain : MeasurableSet domain)
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (htarget : region ⊆ chart.chart.target)
    (hinside : ∀ point ∈ region, chart.chart.symm point ∈ domain)
    {first second : M → ℝ}
    (hequal : first =ᵐ[data.volume.restrict domain] second) :
    first ∘ chart.chart.symm =ᵐ[volume.restrict region] second ∘ chart.chart.symm := by
  let sourceMeasure : Measure chart.chart.source :=
    Measure.comap ((↑) : chart.chart.source → M) data.volume
  let coordinate : chart.chart.source → SpatialPoint := fun point => chart.chart point
  have hsourceMap : sourceMeasure.map ((↑) : chart.chart.source → M) =
      data.volume.restrict chart.chart.source :=
    map_comap_subtype_coe chart.chart.open_source.measurableSet data.volume
  have hchartMeasurable : AEMeasurable chart.chart
      (sourceMeasure.map ((↑) : chart.chart.source → M)) := by
    rw [hsourceMap]
    exact chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet
  have hcoordinateMap : sourceMeasure.map coordinate = chart.coordinateVolume data := by
    calc
      sourceMeasure.map coordinate =
          (sourceMeasure.map ((↑) : chart.chart.source → M)).map chart.chart :=
        (hchartMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable).symm
      _ = chart.coordinateVolume data := by
        change (sourceMeasure.map ((↑) : chart.chart.source → M)).map chart.chart =
          (data.volume.restrict chart.chart.source).map chart.chart
        exact congrArg (fun measure : Measure M => measure.map chart.chart) hsourceMap
  have hcoordinateEmbedding : MeasurableEmbedding coordinate :=
    (MeasurableEmbedding.subtype_coe chart.chart.open_target.measurableSet).comp
      chart.chart.toHomeomorphSourceTarget.toMeasurableEquiv.measurableEmbedding
  have hintrinsic : ∀ᵐ point ∂data.volume,
      point ∈ domain → first point = second point :=
    (ae_restrict_iff' hdomain).mp hequal
  have hsource : ∀ᵐ point ∂data.volume.restrict chart.chart.source,
      chart.chart point ∈ region →
        first (chart.chart.symm (chart.chart point)) =
          second (chart.chart.symm (chart.chart point)) := by
    filter_upwards [ae_restrict_of_ae hintrinsic,
      ae_restrict_mem chart.chart.open_source.measurableSet] with point hequalPoint hpoint
    intro hcoordinate
    have hdomainPoint : point ∈ domain := by
      simpa only [chart.chart.left_inv hpoint] using hinside (chart.chart point) hcoordinate
    simpa only [chart.chart.left_inv hpoint] using hequalPoint hdomainPoint
  have hsourceSubtype : ∀ᵐ point : chart.chart.source ∂sourceMeasure,
      coordinate point ∈ region →
        first (chart.chart.symm (coordinate point)) = second (chart.chart.symm (coordinate point)) :=
    (ae_restrict_iff_subtype chart.chart.open_source.measurableSet).mp hsource
  have hpushforward : ∀ᵐ point ∂chart.coordinateVolume data,
      point ∈ region → first (chart.chart.symm point) = second (chart.chart.symm point) := by
    rw [← hcoordinateMap]
    exact hcoordinateEmbedding.ae_map_iff.mpr hsourceSubtype
  let density : SpatialPoint → ℝ≥0∞ :=
    fun point => ENNReal.ofReal (chart.volumeDensity data point)
  have hweighted : first ∘ chart.chart.symm
      =ᵐ[(volume.withDensity density).restrict region] second ∘ chart.chart.symm := by
    have hrestricted := ae_restrict_of_ae (s := region) hpushforward
    rw [chart.coordinateVolume_eq data hinterior,
      Measure.restrict_restrict_of_subset htarget] at hrestricted
    filter_upwards [hrestricted, ae_restrict_mem hregion] with point hequalPoint hpoint
    exact hequalPoint hpoint
  rw [restrict_withDensity hregion density] at hweighted
  have hdensity : AEMeasurable density (volume.restrict region) :=
    (((chart.volumeDensity_continuousOn data).mono htarget).aemeasurable hregion).ennreal_ofReal
  have hnonzero := (ae_withDensity_iff' hdensity).mp hweighted
  filter_upwards [hnonzero, ae_restrict_mem hregion] with point hequalPoint hpoint
  exact hequalPoint (ne_of_gt (ENNReal.ofReal_pos.mpr (chart.volumeDensity_pos data (htarget hpoint))))

end JSPPenrose.SmoothCoordinateChart
