import JSPPenrose.ScaledBoundaryJet
import JSPPenrose.LocalCoordinateIntegral

/-! Change variables with the metric volume density in an open response chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseChartVolumeMeas : MeasurableSpace M := borel M
local instance ResponseChartVolumeBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem response_chart_integral
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (region : Set SpatialPoint) (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    (function : M → ℝ) (hfunction : ContinuousOn (function ∘ chart.chart.symm) region) :
    (∫ point in chart.chart.symm '' region, function point ∂data.volume) =
      ∫ point in region, chart.volumeDensity data point * function (chart.chart.symm point) := by
  let image := chart.chart.symm '' region
  let coordinateFunction := function ∘ chart.chart.symm
  have himage : IsOpen image := chart.chart.isOpen_image_symm_of_subset_target hregion htarget
  have himageSource : image ⊆ chart.chart.source := by
    rintro point ⟨coordinate, hcoordinate, rfl⟩
    exact chart.chart.map_target (htarget hcoordinate)
  have hmeasurable : AEStronglyMeasurable (region.indicator coordinateFunction)
      (chart.coordinateVolume data) :=
    (aestronglyMeasurable_indicator_iff hregion.measurableSet).mpr
      (hfunction.aestronglyMeasurable hregion.measurableSet)
  have h := chart.integral_volumeDensity data hinterior (region.indicator coordinateFunction) hmeasurable
  have hpull (point : M) (hpoint : point ∈ chart.chart.source) :
      (region.indicator coordinateFunction) (chart.chart point) = image.indicator function point := by
    by_cases hp : chart.chart point ∈ region
    · have hi : point ∈ image := ⟨chart.chart point, hp, chart.chart.left_inv hpoint⟩
      simp only [indicator_of_mem hp, indicator_of_mem hi, coordinateFunction, Function.comp_def,
        chart.chart.left_inv hpoint]
    · have hi : point ∉ image := by
        rintro ⟨coordinate, hc, rfl⟩
        apply hp
        simpa only [chart.chart.right_inv (htarget hc)] using hc
      simp only [indicator_of_notMem hp, indicator_of_notMem hi]
  have hleft : (∫ point in chart.chart.source,
      (region.indicator coordinateFunction) (chart.chart point) ∂data.volume) =
      ∫ point in image, function point ∂data.volume := by
    rw [setIntegral_congr_fun chart.chart.open_source.measurableSet hpull,
      setIntegral_indicator himage.measurableSet, inter_eq_right.mpr himageSource]
  have hweighted : (fun point => chart.volumeDensity data point *
      (region.indicator coordinateFunction) point) =
      region.indicator (fun point => chart.volumeDensity data point * coordinateFunction point) := by
    funext point
    by_cases hp : point ∈ region <;> simp only [Set.indicator, hp, ite_true, ite_false, mul_zero]
  rw [hleft, hweighted, setIntegral_indicator hregion.measurableSet,
    inter_eq_right.mpr htarget] at h
  exact h

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
