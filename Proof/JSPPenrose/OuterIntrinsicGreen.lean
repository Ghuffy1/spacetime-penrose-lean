module

public import JSPPenrose.AdaptedSurfaceNormal
public import JSPPenrose.CoordinateGreen
public import JSPPenrose.CoordinateFaceIntegral
public import JSPPenrose.GreenPartitionCancellation
public import JSPPenrose.InteriorGreen
public import JSPPenrose.LocalCoordinateIntegral
public import JSPPenrose.ScalarSurfaceFluxBound
public import JSPPenrose.EndEnclosure

/-!
The local intrinsic Green identity at an enclosing surface. One inward
smooth chart carries both the volume integral and the canonical outward
normal flux through the actual enclosing surface.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem integral_scalarGreenIntegrand_on_enclosure_eq_surface_flux
    {surface : ClosedSurface M} {endChart : AsymptoticEnd M}
    (enclosure : EndEnclosure surface ((𝓡∂ 3).boundary M) endChart)
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (hside : ∀ point ∈ chart.chart.source,
      point ∈ enclosure.region ↔ 0 ≤ chart.chart point 0)
    (hnormal : ∀ point : surface.carrier, (point : M) ∈ chart.chart.source →
      (enclosure.outwardNormal data).value point =
        -data.unitGradient chart.normalCoordinate (point : M))
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ chart.chart.source) :
    IntegrableOn (data.scalarGreenIntegrand function test) enclosure.region data.volume ∧
    IntegrableOn (fun point => test point * mvfderiv (I := 𝓡∂ 3) function point
      (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point))
      surface.carrier data.surfaceAreaMeasure ∧
    (∫ point in enclosure.region, data.scalarGreenIntegrand function test point ∂data.volume) =
      ∫ point in surface.carrier, test point * mvfderiv (I := 𝓡∂ 3) function point
        (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point)
          ∂data.surfaceAreaMeasure := by
  classical
  let coordinate : SpatialPoint → ℝ := ManifoldMixedGraph.zeroExtendedScalar chart test
  let bulk : SpatialPoint → ℝ := fun point =>
    (∑ index, partialDerivative index coordinate point * chart.scalarFlux data function point index) +
      coordinate point * (Real.sqrt (chart.metricInCoordinates data point).det *
        data.laplacian function (chart.chart.symm point))
  let intrinsic : M → ℝ := data.scalarGreenIntegrand function test
  let pullback : SpatialPoint → ℝ := intrinsic ∘ chart.chart.symm
  let closedUpper : Set SpatialPoint := {point | 0 ≤ point 0}
  let openUpper : Set SpatialPoint := {point | 0 < point 0}
  let normalDensity : M → ℝ := fun point =>
    -mvfderiv (I := 𝓡∂ 3) function point (data.unitGradient chart.normalCoordinate point)
  let outerDensity : M → ℝ := fun point => mvfderiv (I := 𝓡∂ 3) function point
    (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point)
  have hclosedUpper : MeasurableSet closedUpper :=
    (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
  have hopenUpper : MeasurableSet openUpper :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
  have hclosedRegion : MeasurableSet enclosure.region := enclosure.isClosed.measurableSet
  have hsurface : MeasurableSet surface.carrier := surface.isClosed.measurableSet
  have hcoordinate : ContDiff ℝ ∞ coordinate :=
    ManifoldMixedGraph.zeroExtendedScalar_contDiff chart test htest hsupport hsource
  have hcoordinateSupport : HasCompactSupport coordinate :=
    ManifoldMixedGraph.zeroExtendedScalar_hasCompactSupport chart test hsupport hsource
  have htarget : tsupport coordinate ⊆ chart.chart.target := by
    intro point hpoint
    obtain ⟨original, horiginal, rfl⟩ :=
      ManifoldMixedGraph.zeroExtendedScalar_tsupport_subset chart test hsupport hsource hpoint
    exact chart.chart.map_source (hsource horiginal)
  have houtside {point : M} (hpoint : point ∉ chart.chart.source) : intrinsic point = 0 :=
    data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test
      (fun h => hpoint (hsource h))
  have hbulkOutside {point : SpatialPoint} (hpoint : point ∉ chart.chart.target) : bulk point = 0 := by
    have hnotSupport : point ∉ tsupport coordinate := fun h => hpoint (htarget h)
    simp only [bulk, partialDerivative, fderiv_of_notMem_tsupport ℝ hnotSupport,
      _root_.zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport hnotSupport, add_zero]
  have hbulkIdentity (point : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
      chart.volumeDensity data point * intrinsic (chart.chart.symm point) = bulk point := by
    have htestGerm : coordinate ∘ chart.chart =ᶠ[𝓝 (chart.chart.symm point)] test := by
      filter_upwards [chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)]
        with original horiginal
      exact ManifoldMixedGraph.zeroExtendedScalar_chart_apply chart test horiginal
    have hpairing := chart.test_scalarFlux_pairing data function coordinate hpoint
      (hfunction.mdifferentiableAt (by simp)) (hcoordinate.differentiable (by simp) point)
    rw [mvfderiv_eq_of_eventuallyEq htestGerm] at hpairing
    have hvalue : coordinate point = test (chart.chart.symm point) :=
      ManifoldMixedGraph.zeroExtendedScalar_eq_on_target chart test hpoint
    change chart.volumeDensity data point * intrinsic (chart.chart.symm point) =
      (∑ index, partialDerivative index coordinate point * chart.scalarFlux data function point index) +
        coordinate point * (Real.sqrt (chart.metricInCoordinates data point).det *
          data.laplacian function (chart.chart.symm point))
    rw [hpairing, hvalue]
    change Real.sqrt (chart.metricInCoordinates data point).det *
        (mvfderiv (I := 𝓡∂ 3) test (chart.chart.symm point)
            (data.gradient function (chart.chart.symm point)) +
          test (chart.chart.symm point) * data.laplacian function (chart.chart.symm point)) = _
    ring
  have hpullback : AEStronglyMeasurable pullback (chart.coordinateVolume data) :=
    chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
      ((data.scalarGreenIntegrand_continuous hfunction htest).comp_continuousOn
        chart.chart.continuousOn_symm)
  have hvolume := chart.integral_volumeDensity data hinterior
    (closedUpper.indicator pullback) (hpullback.indicator hclosedUpper)
  have hvolumeLeft : (∫ point in chart.chart.source,
      closedUpper.indicator pullback (chart.chart point) ∂data.volume) =
        ∫ point in enclosure.region, intrinsic point ∂data.volume := by
    calc
      _ = ∫ point in chart.chart.source, enclosure.region.indicator intrinsic point ∂data.volume := by
        apply setIntegral_congr_fun chart.chart.open_source.measurableSet
        intro point hpoint
        change closedUpper.indicator pullback (chart.chart point) =
          enclosure.region.indicator intrinsic point
        by_cases hregion : point ∈ enclosure.region
        · have hnonnegative := (hside point hpoint).mp hregion
          rw [indicator_of_mem hnonnegative, indicator_of_mem hregion]
          change intrinsic (chart.chart.symm (chart.chart point)) = intrinsic point
          rw [chart.chart.left_inv hpoint]
        · have hnegative : chart.chart point ∉ closedUpper := fun h => hregion ((hside point hpoint).mpr h)
          rw [indicator_of_notMem hnegative, indicator_of_notMem hregion]
      _ = ∫ point in chart.chart.source ∩ enclosure.region, intrinsic point ∂data.volume :=
        setIntegral_indicator hclosedRegion
      _ = _ := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hclosedRegion inter_subset_right
        intro point hpoint
        exact houtside (fun h => hpoint.2 ⟨h, hpoint.1⟩)
  have hvolumeRight : (∫ point in chart.chart.target, chart.volumeDensity data point *
      closedUpper.indicator pullback point) = ∫ point in openUpper, bulk point := by
    have hequal : (∫ point in chart.chart.target, chart.volumeDensity data point *
        closedUpper.indicator pullback point) =
          ∫ point in chart.chart.target, closedUpper.indicator bulk point := by
      apply setIntegral_congr_fun chart.chart.open_target.measurableSet
      intro point hpoint
      change chart.volumeDensity data point * closedUpper.indicator pullback point =
        closedUpper.indicator bulk point
      by_cases hnonnegative : point ∈ closedUpper
      · rw [indicator_of_mem hnonnegative, indicator_of_mem hnonnegative]
        exact hbulkIdentity point hpoint
      · rw [indicator_of_notMem hnonnegative, indicator_of_notMem hnonnegative, mul_zero]
    have hremove : (∫ point in closedUpper, bulk point) =
        ∫ point in chart.chart.target ∩ closedUpper, bulk point := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hclosedUpper inter_subset_right
      intro point hpoint
      exact hbulkOutside (fun h => hpoint.2 ⟨h, hpoint.1⟩)
    have hclosedOpen : closedUpper =ᵐ[volume] openUpper := by
      apply MeasureTheory.ae_eq_set.mpr
      constructor
      · apply measure_mono_null _ (NeumannReflection.volume_interface (0 : SpatialIndex))
        intro point hpoint
        change 0 ≤ point 0 ∧ ¬ 0 < point 0 at hpoint
        exact le_antisymm (le_of_not_gt hpoint.2) hpoint.1
      · apply measure_mono_null _ (measure_empty : volume (∅ : Set SpatialPoint) = 0)
        intro point hpoint
        change 0 < point 0 ∧ ¬ 0 ≤ point 0 at hpoint
        exact False.elim (hpoint.2 hpoint.1.le)
    rw [hequal, setIntegral_indicator hclosedUpper, ← hremove]
    exact setIntegral_congr_set hclosedOpen
  rw [hvolumeLeft, hvolumeRight] at hvolume
  obtain ⟨_hfaceIntegrable, _hbulkIntegrable, hgreen⟩ :=
    chart.integral_laplacian_test_with_coordinate_face data function coordinate
      (hcoordinate.of_le (by simp)) hcoordinateSupport
      (fun _ hpoint _ => htarget hpoint) (hfunction.of_le (by simp))
  have hfaceTarget : ∀ coordinatePoint : SurfacePoint,
      coordinate (BoundaryModel.inclusion coordinatePoint) ≠ 0 →
        BoundaryModel.inclusion coordinatePoint ∈ chart.chart.target := by
    intro coordinatePoint hnonzero
    exact htarget (subset_tsupport coordinate hnonzero)
  have hface := chart.integral_face_test data normalDensity coordinate hfaceTarget
  have hfaceMembership (point : M) (hpoint : point ∈ chart.chart.source) :
      point ∈ surface.carrier ↔ chart.chart point 0 = 0 := by
    rw [← enclosure.frontier_eq]
    exact ((chart.isImage_zero_of_nonnegative_region_side hside) hpoint).symm
  have hfaceSet : chart.chart.source ∩ {point : M | chart.chart point 0 = 0} =
      chart.chart.source ∩ surface.carrier := by
    ext point
    constructor
    · rintro ⟨hsourcePoint, hzero⟩
      exact ⟨hsourcePoint, (hfaceMembership point hsourcePoint).mpr hzero⟩
    · rintro ⟨hsourcePoint, hsurfacePoint⟩
      exact ⟨hsourcePoint, (hfaceMembership point hsourcePoint).mp hsurfacePoint⟩
  have hnormalDensity (point : M) (hpoint : point ∈ surface.carrier)
      (hchart : point ∈ chart.chart.source) : normalDensity point = outerDensity point := by
    change -mvfderiv (I := 𝓡∂ 3) function point (data.unitGradient chart.normalCoordinate point) =
      mvfderiv (I := 𝓡∂ 3) function point
        (data.surfaceNormalExtension surface (enclosure.outwardNormal data) point)
    rw [SmoothInitialData.surfaceNormalExtension, dite_eq_left hpoint,
      hnormal ⟨point, hpoint⟩ hchart, map_neg]
  have hsurfaceFace : (∫ point in surface.carrier, test point * outerDensity point
      ∂data.surfaceAreaMeasure) =
      ∫ point in chart.chart.source ∩ {point : M | chart.chart point 0 = 0},
        coordinate (chart.chart point) * normalDensity point ∂data.surfaceAreaMeasure := by
    calc
      _ = ∫ point in chart.chart.source ∩ surface.carrier,
          test point * outerDensity point ∂data.surfaceAreaMeasure := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hsurface inter_subset_right
        intro point hpoint
        have hnotSource : point ∉ chart.chart.source := fun h => hpoint.2 ⟨h, hpoint.1⟩
        have htestZero : test point = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnotSource (hsource h))
        change test point * outerDensity point = 0
        rw [htestZero, zero_mul]
      _ = _ := by
        rw [hfaceSet]
        apply setIntegral_congr_fun (chart.chart.open_source.measurableSet.inter hsurface)
        intro point hpoint
        change test point * outerDensity point =
          coordinate (chart.chart point) * normalDensity point
        unfold coordinate
        rw [ManifoldMixedGraph.zeroExtendedScalar_chart_apply chart test hpoint.1,
          hnormalDensity point hpoint.2 hpoint.1]
  have hsurfaceIntegrable : IntegrableOn (fun point => test point * outerDensity point)
      surface.carrier data.surfaceAreaMeasure := by
    have hflux := data.closedSurface_normalDerivative_integrable surface
      (enclosure.outwardNormal data) function hfunction
    exact (hflux.mul_of_hasCompactSupport htest.continuous hsupport).congr_fun
      (fun point _ => mul_comm _ _) hsurface
  refine ⟨data.continuous_integrableOn_compact
      (data.scalarGreenIntegrand_continuous hfunction htest) enclosure.isCompact,
    hsurfaceIntegrable, ?_⟩
  calc
    _ = ∫ point in openUpper, bulk point := hvolume
    _ = _ := hgreen
    _ = _ := hface.symm
    _ = _ := hsurfaceFace.symm

end

end JSPPenrose.SmoothCoordinateChart
