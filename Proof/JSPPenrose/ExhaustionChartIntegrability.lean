import JSPPenrose.PreparedDeformation

/-! Integrability on a chart image is equivalent to integrability in coordinate volume with the density factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem

local instance ExhaustionChartIntegrabilityMeas : MeasurableSpace M := borel M
local instance ExhaustionChartIntegrabilityBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem chart_integrability (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (region : Set SpatialPoint) (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    (function : M → ℝ) (hfunction : ContinuousOn (function ∘ chart.chart.symm) region) :
    IntegrableOn function (chart.chart.symm '' region) data.volume ↔
      IntegrableOn (fun y => chart.volumeDensity data y * function (chart.chart.symm y)) region volume := by
  let image := chart.chart.symm '' region
  let coordinateFunction := function ∘ chart.chart.symm
  have himage : IsOpen image := chart.chart.isOpen_image_symm_of_subset_target hregion htarget
  have himageSource : image ⊆ chart.chart.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact chart.chart.map_target (htarget hy)
  have hm : AEStronglyMeasurable (region.indicator coordinateFunction)
      (chart.coordinateVolume data) :=
    (aestronglyMeasurable_indicator_iff hregion.measurableSet).mpr
      (hfunction.aestronglyMeasurable hregion.measurableSet)
  have hc : AEMeasurable chart.chart (data.volume.restrict chart.chart.source) :=
    chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet
  have he : (region.indicator coordinateFunction ∘ chart.chart) =ᵐ[data.volume.restrict chart.chart.source]
      image.indicator function := by
    filter_upwards [ae_restrict_mem chart.chart.open_source.measurableSet] with p hp
    by_cases h : chart.chart p ∈ region
    · have hi : p ∈ image := ⟨chart.chart p,h,chart.chart.left_inv hp⟩
      simp only [Function.comp_apply,indicator_of_mem h,indicator_of_mem hi,coordinateFunction,
        chart.chart.left_inv hp]
    have hi : p ∉ image := by
      rintro ⟨y,hy,rfl⟩
      exact h (by rwa [chart.chart.right_inv (htarget hy)])
    simp only [Function.comp_apply,indicator_of_notMem h,indicator_of_notMem hi]
  have h1 : Integrable (region.indicator coordinateFunction) (chart.coordinateVolume data) ↔
      IntegrableOn function image data.volume := by
    change Integrable (region.indicator coordinateFunction)
      (Measure.map chart.chart (data.volume.restrict chart.chart.source)) ↔ _
    rw [integrable_map_measure hm hc,integrable_congr he,
      integrable_indicator_iff himage.measurableSet]
    unfold IntegrableOn
    rw [Measure.restrict_restrict himage.measurableSet,inter_eq_left.mpr himageSource]
  rw [← h1,integrable_indicator_iff hregion.measurableSet,chart.coordinateVolume_eq data hinterior]
  unfold IntegrableOn
  rw [Measure.restrict_restrict hregion.measurableSet,inter_eq_left.mpr htarget,
    restrict_withDensity hregion.measurableSet]
  have h := integrable_withDensity_iff_integrable_smul₀'
    (μ := (volume : Measure SpatialPoint).restrict region)
    (g := coordinateFunction)
    (((chart.volumeDensity_continuousOn data).mono htarget).aemeasurable hregion.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simpa only [coordinateFunction,Function.comp_apply,
    ENNReal.toReal_ofReal (chart.volumeDensity_nonneg data _),smul_eq_mul] using h

end JSPPenrose.FixedProfileJet.ExhaustionData
