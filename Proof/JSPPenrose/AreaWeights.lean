import JSPPenrose.MixedPath

/-! Surface chart integration, adapted from JSPPenrose.SurfaceAreaWeight using the common measurable instances. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Velocity.AreaChange
open EmbeddedSurface
attribute [local instance] Robinson.Separation.cutMeasurable Robinson.Separation.cutBorel
open Bundle Filter Manifold MeasureTheory Set
open scoped Classical ContDiff ENNReal Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem measurableSet_surfaceChart_image (center : S) {region : Set S}
    (hregion : MeasurableSet region)
    (hsource : region ⊆ (extChartAt (𝓡 2) center).source) :
    MeasurableSet ((extChartAt (𝓡 2) center) '' region) := by
  let chart := extChartAt (𝓡 2) center
  let inverse := chart.target.piecewise chart.symm (fun _ => center)
  have hinverse : Measurable inverse :=
    (continuousOn_extChartAt_symm center).measurable_piecewise continuousOn_const
      (isOpen_extChartAt_target center).measurableSet
  have himage : chart '' region = chart.target ∩ inverse ⁻¹' region := by
    rw [chart.image_eq_target_inter_inv_preimage hsource]
    ext coordinate
    by_cases hcoordinate : coordinate ∈ chart.target
    · simp only [mem_inter_iff, hcoordinate, true_and, mem_preimage]
      rw [show inverse coordinate = chart.symm coordinate from piecewise_eq_of_mem _ _ _ hcoordinate]
    · simp only [mem_inter_iff, hcoordinate, false_and]
  rw [himage]
  exact (isOpen_extChartAt_target center).measurableSet.inter (hinverse hregion)

theorem chartAreaMeasure_restrict_image (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {region : Set S} (hregion : MeasurableSet region)
    (hsource : region ⊆ (extChartAt (𝓡 2) center).source) :
    Measure.map (extChartAt (𝓡 2) center) ((surface.inducedAreaMeasure data).restrict region) =
      ((volume : Measure SurfacePoint).withDensity
        (fun coordinate => ENNReal.ofReal (surface.chartAreaDensity data center coordinate))).restrict
          ((extChartAt (𝓡 2) center) '' region) := by
  let chart := extChartAt (𝓡 2) center
  have himage := measurableSet_surfaceChart_image center hregion hsource
  have htarget : chart '' region ⊆ chart.target := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact chart.map_source (hsource hpoint)
  have hpreimage : chart ⁻¹' (chart '' region) ∩ chart.source = region := by
    ext point
    constructor
    · rintro ⟨⟨other, hother, hequal⟩, hpoint⟩
      have : other = point := chart.injOn (hsource hother) hpoint hequal
      simpa only [← this] using hother
    · intro hpoint
      exact ⟨⟨point, hpoint, rfl⟩, hsource hpoint⟩
  have hmap := Measure.restrict_map_of_aemeasurable
    ((continuousOn_extChartAt center).aemeasurable (isOpen_extChartAt_source center).measurableSet)
    (μ := (surface.inducedAreaMeasure data).restrict chart.source) himage
  rw [Measure.restrict_restrict₀ ((continuousOn_extChartAt center).aemeasurable
      (isOpen_extChartAt_source center).measurableSet |>.nullMeasurable himage)] at hmap
  change (surface.chartAreaMeasure data center).restrict (chart '' region) = _ at hmap
  rw [surface.chartAreaMeasure_eq data center,
    Measure.restrict_restrict_of_subset htarget, hpreimage] at hmap
  exact hmap.symm

theorem lintegral_inducedArea_chart_weight (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (weight : S → ℝ≥0∞) (hweight : Continuous weight)
    {region : Set S} (hregion : MeasurableSet region)
    (hsource : region ⊆ (extChartAt (𝓡 2) center).source) :
    (∫⁻ point in region, weight point ∂surface.inducedAreaMeasure data) =
      ∫⁻ coordinate in (extChartAt (𝓡 2) center) '' region,
        ENNReal.ofReal (surface.chartAreaDensity data center coordinate) *
          weight ((extChartAt (𝓡 2) center).symm coordinate) := by
  let chart := extChartAt (𝓡 2) center
  let measure := surface.inducedAreaMeasure data
  let image := chart '' region
  let density := fun coordinate => ENNReal.ofReal (surface.chartAreaDensity data center coordinate)
  let function := fun coordinate => weight (chart.symm coordinate)
  have himage : MeasurableSet image := measurableSet_surfaceChart_image center hregion hsource
  have htarget : image ⊆ chart.target := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact chart.map_source (hsource hpoint)
  have hdensityContinuous : ContinuousOn (surface.chartAreaDensity data center) image :=
    fun coordinate hcoordinate => (surface.chartAreaDensity_contDiffAt data center
      (htarget hcoordinate)).continuousAt.continuousWithinAt
  have hdensity : AEMeasurable density ((volume : Measure SurfacePoint).restrict image) :=
    (ContinuousOn.aemeasurable hdensityContinuous himage).ennreal_ofReal
  have hfunction : AEMeasurable function
      (Measure.map chart (measure.restrict region)) := by
    rw [chartAreaMeasure_restrict_image surface data center hregion hsource]
    exact ((hweight.comp_continuousOn (continuousOn_extChartAt_symm center)).mono htarget).aemeasurable himage
  have hmap := lintegral_map' hfunction
    (((continuousOn_extChartAt center).mono hsource).aemeasurable hregion (μ := measure))
  have hroundtrip : (∫⁻ point in region, function (chart point) ∂measure) =
      ∫⁻ point in region, weight point ∂measure := by
    apply setLIntegral_congr_fun hregion
    intro point hpoint
    change weight (chart.symm (chart point)) = weight point
    rw [chart.left_inv (hsource hpoint)]
  rw [hroundtrip, chartAreaMeasure_restrict_image surface data center hregion hsource] at hmap
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀
    (volume : Measure SurfacePoint) hdensity function himage
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hmap
  exact hmap.symm


end Robinson.Moments.Velocity.AreaChange

end JSPPenrose.FixedProfileJet.ExhaustionData
