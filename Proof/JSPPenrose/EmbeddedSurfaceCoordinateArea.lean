module

public import JSPPenrose.EmbeddedSurfaceCoordinateDensity
public import JSPPenrose.EmbeddedSurfaceArea
public import JSPPenrose.LocalMeasureComparison

/-!
The surface area measure has the square-root induced determinant density
in every surface chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Bundle NNReal

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [T2Space S]

local instance : MeasurableSpace S := borel _
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace M := borel _
local instance : BorelSpace M := ⟨rfl⟩

/-- Push the actual intrinsic surface measure into the chosen surface chart. -/
def chartAreaMeasure (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) : Measure SurfacePoint :=
  Measure.map (extChartAt (𝓡 2) center)
    ((surface.inducedAreaMeasure data).restrict (extChartAt (𝓡 2) center).source)

theorem chartAreaMeasure_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) {region : Set SurfacePoint} (hregion : MeasurableSet region)
    (htarget : region ⊆ (extChartAt (𝓡 2) center).target) :
    surface.chartAreaMeasure data center region =
      surface.inducedAreaMeasure data ((extChartAt (𝓡 2) center).symm '' region) := by
  rw [chartAreaMeasure, Measure.map_apply_of_aemeasurable
    ((continuousOn_extChartAt center).aemeasurable (isOpen_extChartAt_source center).measurableSet)
      hregion,
    Measure.restrict_apply' (isOpen_extChartAt_source center).measurableSet, inter_comm]
  congr 1
  exact ((extChartAt (𝓡 2) center).symm_image_eq_source_inter_preimage htarget).symm

theorem chartAreaMeasure_local_comparison (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chartCenter : S) {center : SurfacePoint}
    (hcenter : center ∈ (extChartAt (𝓡 2) chartCenter).target)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 center, neighborhood ⊆ (extChartAt (𝓡 2) chartCenter).target ∧
      ∀ region, MeasurableSet region → region ⊆ neighborhood →
        surface.chartAreaMeasure data chartCenter region ≤ (factor : ℝ≥0∞) ^ 3 *
          ((volume : Measure SurfacePoint).withDensity
            (fun point => ENNReal.ofReal (surface.chartAreaDensity data chartCenter point))) region ∧
        ((volume : Measure SurfacePoint).withDensity
            (fun point => ENNReal.ofReal (surface.chartAreaDensity data chartCenter point))) region ≤
          (factor : ℝ≥0∞) ^ 3 * surface.chartAreaMeasure data chartCenter region := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SurfacePoint (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, (surface.inducedMetric_contMDiff data).continuous,
      fun _ _ _ => rfl⟩
  letI : EMetricSpace S := surface.inducedEMetricSpace data
  letI : IsRiemannianManifold (𝓡 2) S := ⟨fun _ _ => rfl⟩
  let basePoint := (extChartAt (𝓡 2) chartCenter).symm center
  letI : MeasurableSpace (SurfaceTangent basePoint) := borel _
  letI : BorelSpace (SurfaceTangent basePoint) := ⟨rfl⟩
  let jacobian : SurfacePoint → ℝ := fun point =>
    (fderiv ℝ (chartNormalizedTransition chartCenter center) point).toLinearMap.normDet
  have hjacobian : ContinuousAt jacobian center := GeometricMeasure.continuousAt_normDet_fderiv
    (surface.chartNormalizedTransition_contDiffAt data chartCenter center hcenter
      (mem_extChartAt_source basePoint))
  have hjacobianValue : jacobian center = surface.chartAreaDensity data chartCenter center := by
    dsimp only [jacobian]
    rw [surface.chartNormalizedTransition_fderiv_self data chartCenter hcenter]
    exact surface.chartInverseDifferential_normDet data chartCenter hcenter
  have hdensity := (surface.chartAreaDensity_contDiffAt data chartCenter hcenter).continuousAt
  have hdensityPositive := surface.chartAreaDensity_pos data chartCenter hcenter
  have hfactorReal : 1 < (factor : ℝ) := by exact_mod_cast hfactor
  have hupper : ∀ᶠ point in 𝓝 center,
      jacobian point < (factor : ℝ) * surface.chartAreaDensity data chartCenter point :=
    hjacobian.eventually_lt (continuousAt_const.mul hdensity) (by rw [hjacobianValue]; nlinarith)
  have hlower : ∀ᶠ point in 𝓝 center,
      surface.chartAreaDensity data chartCenter point < (factor : ℝ) * jacobian point :=
    hdensity.eventually_lt (continuousAt_const.mul hjacobian) (by rw [hjacobianValue]; nlinarith)
  obtain ⟨localSet, hlocalSet, hlocalSource, hcomparison⟩ :=
    RiemannianVolume.normalizedChart_volume_comparison (I := 𝓡 2) 2 basePoint
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := basePoint)) hfactor
  have hpreimage : (extChartAt (𝓡 2) chartCenter).symm ⁻¹' localSet ∈ 𝓝 center :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) chartCenter center hcenter).contMDiffAt
      (extChartAt_target_mem_nhds' hcenter)).continuousAt.preimage_mem_nhds hlocalSet
  let neighborhood := (extChartAt (𝓡 2) chartCenter).target ∩
    (extChartAt (𝓡 2) chartCenter).symm ⁻¹' localSet ∩
    {point | jacobian point < (factor : ℝ) * surface.chartAreaDensity data chartCenter point} ∩
    {point | surface.chartAreaDensity data chartCenter point < (factor : ℝ) * jacobian point}
  have hneighborhood : neighborhood ∈ 𝓝 center :=
    inter_mem (inter_mem (inter_mem (extChartAt_target_mem_nhds' hcenter) hpreimage) hupper) hlower
  refine ⟨neighborhood, hneighborhood, fun _ h => h.1.1.1, ?_⟩
  intro region hregion hcontained
  have htarget : region ⊆ (extChartAt (𝓡 2) chartCenter).target :=
    fun point hpoint => (hcontained hpoint).1.1.1
  have hlocalImage : (extChartAt (𝓡 2) chartCenter).symm '' region ⊆ localSet := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hcontained hpoint).1.1.2
  have hlinear := hcomparison ((extChartAt (𝓡 2) chartCenter).symm '' region) hlocalImage
  have hchange := surface.chartNormalizedTransition_volume data chartCenter center hregion
    htarget (hlocalImage.trans hlocalSource)
  have himage : RiemannianVolume.normalizedChart (I := 𝓡 2) basePoint ''
      ((extChartAt (𝓡 2) chartCenter).symm '' region) =
      chartNormalizedTransition chartCenter center '' region := by
    rw [image_image]
    rfl
  rw [himage, hchange] at hlinear
  change (∫⁻ point in region, ENNReal.ofReal (jacobian point)) ≤ (factor : ℝ≥0∞) ^ 2 *
      surface.inducedAreaMeasure data ((extChartAt (𝓡 2) chartCenter).symm '' region) ∧
    surface.inducedAreaMeasure data ((extChartAt (𝓡 2) chartCenter).symm '' region) ≤
      (factor : ℝ≥0∞) ^ 2 * ∫⁻ point in region, ENNReal.ofReal (jacobian point) at hlinear
  have hupperIntegral : (∫⁻ point in region, ENNReal.ofReal (jacobian point)) ≤
      (factor : ℝ≥0∞) * ∫⁻ point in region,
        ENNReal.ofReal (surface.chartAreaDensity data chartCenter point) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hregion
    intro point hpoint
    have h := ENNReal.ofReal_le_ofReal (hcontained hpoint).1.2.le
    simpa only [ENNReal.ofReal_mul (p := (factor : ℝ)) factor.property,
      ENNReal.ofReal_coe_nnreal] using h
  have hlowerIntegral : (∫⁻ point in region,
        ENNReal.ofReal (surface.chartAreaDensity data chartCenter point)) ≤
      (factor : ℝ≥0∞) * ∫⁻ point in region, ENNReal.ofReal (jacobian point) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hregion
    intro point hpoint
    have h := ENNReal.ofReal_le_ofReal (hcontained hpoint).2.le
    simpa only [ENNReal.ofReal_mul (p := (factor : ℝ)) factor.property,
      ENNReal.ofReal_coe_nnreal] using h
  rw [surface.chartAreaMeasure_apply data chartCenter hregion htarget, withDensity_apply _ hregion]
  constructor
  · calc
      surface.inducedAreaMeasure data ((extChartAt (𝓡 2) chartCenter).symm '' region) ≤
          (factor : ℝ≥0∞) ^ 2 * ∫⁻ point in region, ENNReal.ofReal (jacobian point) := hlinear.2
      _ ≤ (factor : ℝ≥0∞) ^ 2 * ((factor : ℝ≥0∞) * ∫⁻ point in region,
          ENNReal.ofReal (surface.chartAreaDensity data chartCenter point)) := by
            exact mul_le_mul_right hupperIntegral ((factor : ℝ≥0∞) ^ 2)
      _ = _ := by ring
  · calc
      (∫⁻ point in region, ENNReal.ofReal (surface.chartAreaDensity data chartCenter point)) ≤
          (factor : ℝ≥0∞) * ∫⁻ point in region, ENNReal.ofReal (jacobian point) := hlowerIntegral
      _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) ^ 2 *
          surface.inducedAreaMeasure data ((extChartAt (𝓡 2) chartCenter).symm '' region)) := by
            gcongr
            exact hlinear.1
      _ = _ := by ring

/-- The intrinsic induced area has the exact positive metric determinant density. -/
theorem inducedAreaMeasure_chart_image (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chartCenter : S) {region : Set SurfacePoint}
    (hregion : MeasurableSet region) (htarget : region ⊆ (extChartAt (𝓡 2) chartCenter).target) :
    surface.inducedAreaMeasure data ((extChartAt (𝓡 2) chartCenter).symm '' region) =
      ∫⁻ point in region, ENNReal.ofReal (surface.chartAreaDensity data chartCenter point) := by
  have h := GeometricMeasure.measure_eq_of_locally_arbitrarily_close
    (surface.chartAreaMeasure data chartCenter)
    ((volume : Measure SurfacePoint).withDensity
      (fun point => ENNReal.ofReal (surface.chartAreaDensity data chartCenter point)))
    hregion (HereditarilyLindelofSpace.isLindelof region) 3 (by
      intro factor hfactor center hcenter
      obtain ⟨neighborhood, hneighborhood, -, hcomparison⟩ :=
        surface.chartAreaMeasure_local_comparison data chartCenter (htarget hcenter) hfactor
      exact ⟨neighborhood, hneighborhood, hcomparison⟩)
  rwa [surface.chartAreaMeasure_apply data chartCenter hregion htarget, withDensity_apply _ hregion] at h

/-- The original ambient Hausdorff surface measure has the same coordinate density. -/
theorem surfaceAreaMeasure_chart_image (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (himage : MeasurableSet (range surface.map))
    (chartCenter : S) {region : Set SurfacePoint} (hregion : MeasurableSet region)
    (htarget : region ⊆ (extChartAt (𝓡 2) chartCenter).target) :
    data.surfaceAreaMeasure (surface.map '' ((extChartAt (𝓡 2) chartCenter).symm '' region)) =
      ∫⁻ point in region, ENNReal.ofReal (surface.chartAreaDensity data chartCenter point) := by
  have hsurfaceMeasurable : MeasurableSet ((extChartAt (𝓡 2) chartCenter).symm '' region) := by
    classical
    let chartSource := (extChartAt (𝓡 2) chartCenter).source
    let extension := chartSource.piecewise (extChartAt (𝓡 2) chartCenter) (fun _ => 0)
    have hextension : Measurable extension :=
      (continuousOn_extChartAt chartCenter).measurable_piecewise continuousOn_const
        (isOpen_extChartAt_source chartCenter).measurableSet
    rw [(extChartAt (𝓡 2) chartCenter).symm_image_eq_source_inter_preimage htarget]
    have hequal : (extChartAt (𝓡 2) chartCenter).source ∩
        (extChartAt (𝓡 2) chartCenter) ⁻¹' region = chartSource ∩ extension ⁻¹' region := by
      ext point
      change (point ∈ chartSource ∧ (extChartAt (𝓡 2) chartCenter) point ∈ region) ↔
        (point ∈ chartSource ∧ extension point ∈ region)
      by_cases hpoint : point ∈ chartSource
      · simp only [hpoint, true_and, extension, piecewise_eq_of_mem chartSource _ _ hpoint]
      · simp only [hpoint, false_and]
    rw [hequal]
    exact (isOpen_extChartAt_source chartCenter).measurableSet.inter (hextension hregion)
  have hsurfaceLindelof : IsLindelof ((extChartAt (𝓡 2) chartCenter).symm '' region) :=
    (HereditarilyLindelofSpace.isLindelof region).image_of_continuousOn
      ((continuousOn_extChartAt_symm chartCenter).mono htarget)
  rw [surface.surfaceAreaMeasure_image_eq_induced data himage hsurfaceMeasurable hsurfaceLindelof]
  exact surface.inducedAreaMeasure_chart_image data chartCenter hregion htarget

theorem surfaceAreaMeasure_chart_image_of_compact [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (chartCenter : S)
    {region : Set SurfacePoint} (hregion : MeasurableSet region)
    (htarget : region ⊆ (extChartAt (𝓡 2) chartCenter).target) :
    data.surfaceAreaMeasure (surface.map '' ((extChartAt (𝓡 2) chartCenter).symm '' region)) =
      ∫⁻ point in region, ENNReal.ofReal (surface.chartAreaDensity data chartCenter point) :=
  surface.surfaceAreaMeasure_chart_image data surface.compact_range.isClosed.measurableSet
    chartCenter hregion htarget

end

end JSPPenrose.EmbeddedSurface
