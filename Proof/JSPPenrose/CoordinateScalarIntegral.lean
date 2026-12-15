module

public import JSPPenrose.CoordinateTestPairing
public import JSPPenrose.WeightedInteriorCoefficients

/-! The scalar source transport uses its original local continuity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance coordinateScalarMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateScalarBorelSpace : BorelSpace M := ⟨rfl⟩

theorem integral_source_coordinateTest (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (domain : Set M) (hopen : IsOpen domain)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (source : M → ℝ) (hsource : ContinuousOn source domain)
    (region : Set SpatialPoint) (htarget : region ⊆ chart.chart.target)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestRegion : tsupport test ⊆ region)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    (∫ point in domain, source point * chart.coordinateTestLift test point ∂data.volume) =
      ∫ point in region, chart.weightedSource data source point * test point := by
  have htestTarget : tsupport test ⊆ chart.chart.target := htestRegion.trans htarget
  have hsupportDomain : tsupport (chart.coordinateTestLift test) ⊆ domain :=
    (chart.coordinateTestLift_tsupport_subset test hsupport htestTarget).trans hdomain
  have hzero : ∀ point, point ∉ domain → source point * chart.coordinateTestLift test point = 0 := by
    intro point hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hsupportDomain hs)), mul_zero]
  have hcontinuous : Continuous (fun point => source point * chart.coordinateTestLift test point) := by
    apply continuous_iff_continuousAt.mpr
    intro point
    by_cases hp : point ∈ domain
    · exact ((hsource point hp).continuousAt (hopen.mem_nhds hp)).mul
        (chart.coordinateTestLift_contMDiff test htest hsupport htestTarget).continuous.continuousAt
    · have houtside : point ∉ tsupport (chart.coordinateTestLift test) := fun hs => hp (hsupportDomain hs)
      have hlocal : (fun other => source other * chart.coordinateTestLift test other) =ᶠ[𝓝 point] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp houtside] with other hother
        simp only [hother, mul_zero, Pi.zero_apply]
      exact hlocal.continuousAt
  have hmeasurable : AEStronglyMeasurable
      (fun point => source (chart.chart.symm point) * test point) (chart.coordinateVolume data) := by
    apply chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
    have h := hcontinuous.comp_continuousOn chart.chart.continuousOn_symm
    apply h.congr
    intro point hp
    simp only [Function.comp_apply, chart.coordinateTestLift_pullback test hp]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    chart.integral_coordinateTestLift data hinterior source test hmeasurable]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet htarget
  intro point hp
  rw [image_eq_zero_of_notMem_tsupport (fun hs => hp.2 (htestRegion hs)), mul_zero]

end

end JSPPenrose.SmoothCoordinateChart
