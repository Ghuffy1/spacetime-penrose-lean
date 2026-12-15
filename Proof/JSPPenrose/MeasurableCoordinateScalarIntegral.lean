module

public import JSPPenrose.CoordinateScalarIntegral
public import JSPPenrose.LocalCoordinateVolumeFormula

/-! An almost-everywhere measurable bulk source retains its original interior test pairing. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance measurableScalarMeasurableSpace : MeasurableSpace M := borel M
local instance measurableScalarBorelSpace : BorelSpace M := ⟨rfl⟩

theorem measurable_integral_source_coordinateTest
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (domain : Set M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (source : M → ℝ) (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (htarget : region ⊆ chart.chart.target)
    (hsource : AEStronglyMeasurable (source ∘ chart.chart.symm) (volume.restrict region))
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestRegion : tsupport test ⊆ region)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    (∫ point in domain, source point * chart.coordinateTestLift test point ∂data.volume) =
      ∫ point in region, chart.weightedSource data source point * test point := by
  let product := fun point => source (chart.chart.symm point) * test point
  have hproduct : AEStronglyMeasurable product (volume.restrict region) :=
    hsource.mul htest.continuous.aestronglyMeasurable
  have hextended : AEStronglyMeasurable (region.indicator product) volume :=
    (aestronglyMeasurable_indicator_iff hregion).mpr hproduct
  have hproductEqual : region.indicator product = product := by
    funext point
    by_cases hp : point ∈ region
    · exact indicator_of_mem hp product
    · rw [indicator_of_notMem hp]
      dsimp only [product]
      rw [image_eq_zero_of_notMem_tsupport (fun h => hp (htestRegion h)), mul_zero]
  have hac : chart.coordinateVolume data ≪ volume := by
    rw [chart.coordinateVolume_eq data hinterior]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  have hmeasurable : AEStronglyMeasurable product (chart.coordinateVolume data) := by
    rw [← hproductEqual]
    exact hextended.mono_ac hac
  have hsupportDomain : tsupport (chart.coordinateTestLift test) ⊆ domain :=
    (chart.coordinateTestLift_tsupport_subset test hsupport (htestRegion.trans htarget)).trans hdomain
  have hzero : ∀ point, point ∉ domain → source point * chart.coordinateTestLift test point = 0 := by
    intro point hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hsupportDomain hs)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    chart.integral_coordinateTestLift data hinterior source test hmeasurable]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet htarget
  intro point hp
  rw [image_eq_zero_of_notMem_tsupport (fun hs => hp.2 (htestRegion hs)), mul_zero]

end

end JSPPenrose.SmoothCoordinateChart
