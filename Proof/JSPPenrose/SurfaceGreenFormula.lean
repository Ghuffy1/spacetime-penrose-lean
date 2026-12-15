module

public import JSPPenrose.SurfaceGreenIntegrand
public import JSPPenrose.SurfaceCoordinateTest
public import JSPPenrose.SurfaceLaplacianCoordinates

/-!
Integration by parts for the actual induced metric on a smooth compact
surface, derived from its coordinate area density and local calculus.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance surfaceGreenFormulaAmbientMeasurableSpace : MeasurableSpace M := borel M
local instance surfaceGreenFormulaAmbientBorelSpace : BorelSpace M := ⟨rfl⟩
local instance surfaceGreenFormulaSurfaceMeasurableSpace : MeasurableSpace S := borel S
local instance surfaceGreenFormulaSurfaceBorelSpace : BorelSpace S := ⟨rfl⟩

theorem integral_surfaceGreenIntegrand_of_support_in_chart
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    (function test : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ (extChartAt (𝓡 2) center).source) :
    (∫ point, surface.surfaceGreenIntegrand data function test point
      ∂surface.inducedAreaMeasure data) = 0 := by
  let coordinate : SurfacePoint → ℝ := surfaceCoordinateTest center test
  let metric : SurfaceCalculus.MetricField := surface.surfaceChartMetric data center
  let coordinateIntegrand : SurfacePoint → ℝ := fun point =>
    (∑ index, SurfaceCalculus.partialDerivative index coordinate point *
      SurfaceCalculus.laplacianFluxVector metric (function ∘ (extChartAt (𝓡 2) center).symm) point index) +
      coordinate point * Real.sqrt (metric point).det *
        SurfaceCalculus.coordinateLaplacian metric (function ∘ (extChartAt (𝓡 2) center).symm) point
  have hcoordinate : ContDiff ℝ ∞ coordinate := surfaceCoordinateTest_contDiff center test htest hsupport hsource
  have hcoordinateSupport : HasCompactSupport coordinate :=
    surfaceCoordinateTest_hasCompactSupport center test hsupport hsource
  have htarget : tsupport coordinate ⊆ (extChartAt (𝓡 2) center).target :=
    surfaceCoordinateTest_tsupport_subset_target center test hsupport hsource
  have htargetChart {point : SurfacePoint} (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
      point ∈ (chartAt SurfacePoint center).target := by
    rwa [surfaceChart_target_eq center] at hpoint
  have hpullback : ContDiffOn ℝ ∞ (function ∘ (extChartAt (𝓡 2) center).symm)
      (extChartAt (𝓡 2) center).target :=
    (hfunction.comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn
  have hzeroCoordinate : (∫ point, coordinateIntegrand point) = 0 :=
    SurfaceCalculus.integral_coordinate_laplacian_test metric
      (function ∘ (extChartAt (𝓡 2) center).symm) coordinate
      (hcoordinate.of_le (by simp)) hcoordinateSupport
      (fun point hpoint => surface.surfaceChartMetric_contDiffAt data center (htargetChart (htarget hpoint)))
      (fun point hpoint => (hpullback.contDiffAt
        ((isOpen_extChartAt_target center).mem_nhds (htarget hpoint))).of_le (by simp))
      (fun point hpoint => (surface.surfaceChartMetric_posDef data center (htargetChart (htarget hpoint))).det_pos)
      (surface.surfaceChartMetric_symmetric data center)
  have hcoordinateZeroOutside : ∀ point, point ∉ (extChartAt (𝓡 2) center).target →
      coordinateIntegrand point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport coordinate := fun h => hpoint (htarget h)
    change (∑ index, SurfaceCalculus.partialDerivative index coordinate point *
      SurfaceCalculus.laplacianFluxVector metric (function ∘ (extChartAt (𝓡 2) center).symm) point index) +
      coordinate point * Real.sqrt (metric point).det *
        SurfaceCalculus.coordinateLaplacian metric (function ∘ (extChartAt (𝓡 2) center).symm) point = 0
    simp only [SurfaceCalculus.partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      ContinuousLinearMap.zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport houtside, add_zero]
  have hcoordinateIdentity (point : SurfacePoint) (hpoint : point ∈ (extChartAt (𝓡 2) center).target) :
      surface.chartAreaDensity data center point *
        surface.surfaceGreenIntegrand data function test ((extChartAt (𝓡 2) center).symm point) =
      coordinateIntegrand point := by
    have hderivative := (surfaceCoordinateTest_eventuallyEq center test hpoint).fderiv_eq (𝕜 := ℝ)
    have hpartial (index : Fin 2) : SurfaceCalculus.partialDerivative index coordinate point =
        SurfaceCalculus.partialDerivative index (test ∘ (extChartAt (𝓡 2) center).symm) point := by
      change fderiv ℝ (surfaceCoordinateTest center test) point (SurfaceCalculus.direction index) = _
      rw [hderivative]
      rfl
    have hvalue : coordinate point = test ((extChartAt (𝓡 2) center).symm point) :=
      surfaceCoordinateTest_eq_on_target center test hpoint
    have hdensity : Real.sqrt (metric point).det = surface.chartAreaDensity data center point :=
      surface.surfaceChartMetric_density data center point
    have hfluxPairing :
        (∑ index, SurfaceCalculus.partialDerivative index coordinate point *
          SurfaceCalculus.laplacianFluxVector metric
            (function ∘ (extChartAt (𝓡 2) center).symm) point index) =
        Real.sqrt (metric point).det *
          (∑ first, ∑ second, (metric point)⁻¹ first second *
            SurfaceCalculus.partialDerivative first (test ∘ (extChartAt (𝓡 2) center).symm) point *
            SurfaceCalculus.partialDerivative second (function ∘ (extChartAt (𝓡 2) center).symm) point) := by
      simp only [SurfaceCalculus.laplacianFluxVector, SurfaceCalculus.weightedInverseMetric,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, hpartial]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      ring
    change surface.chartAreaDensity data center point *
        (mvfderiv (I := 𝓡 2) test ((extChartAt (𝓡 2) center).symm point)
            (surface.surfaceGradient data function ((extChartAt (𝓡 2) center).symm point)) +
          test ((extChartAt (𝓡 2) center).symm point) *
            surface.surfaceLaplacian data function ((extChartAt (𝓡 2) center).symm point)) = _
    rw [← surface.surfaceGradient_pairing data test,
      surface.surfaceGradient_pairing_eq_coordinates data center test function hpoint
        (htest.mdifferentiableAt (by simp)) (hfunction.mdifferentiableAt (by simp)),
      surface.surfaceLaplacian_eq_coordinates data center function hfunction hpoint]
    dsimp only [coordinateIntegrand]
    rw [hfluxPairing, hvalue]
    simp only [hdensity]
    change surface.chartAreaDensity data center point *
        ((∑ first, ∑ second, (metric point)⁻¹ first second *
          SurfaceCalculus.partialDerivative first (test ∘ (extChartAt (𝓡 2) center).symm) point *
          SurfaceCalculus.partialDerivative second (function ∘ (extChartAt (𝓡 2) center).symm) point) +
        test ((extChartAt (𝓡 2) center).symm point) *
          SurfaceCalculus.coordinateLaplacian metric (function ∘ (extChartAt (𝓡 2) center).symm) point) = _
    ring
  have houtside : ∀ point, point ∉ (extChartAt (𝓡 2) center).source →
      surface.surfaceGreenIntegrand data function test point = 0 := by
    intro point hpoint
    exact surface.surfaceGreenIntegrand_eq_zero_of_notMem_tsupport data function test
      (fun h => hpoint (hsource h))
  calc
    _ = ∫ point in (extChartAt (𝓡 2) center).source,
        surface.surfaceGreenIntegrand data function test point ∂surface.inducedAreaMeasure data :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtside).symm
    _ = ∫ point in (extChartAt (𝓡 2) center).target, surface.chartAreaDensity data center point *
        surface.surfaceGreenIntegrand data function test ((extChartAt (𝓡 2) center).symm point) :=
      surface.integral_inducedArea_coordinates data center _
        (surface.surfaceGreenIntegrand_continuous data hfunction htest)
    _ = ∫ point in (extChartAt (𝓡 2) center).target, coordinateIntegrand point :=
      setIntegral_congr_fun (isOpen_extChartAt_target center).measurableSet hcoordinateIdentity
    _ = ∫ point, coordinateIntegrand point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hcoordinateZeroOutside
    _ = 0 := hzeroCoordinate

theorem integral_surfaceLaplacian_eq_zero [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) :
    (∫ point, surface.surfaceLaplacian data function point ∂surface.inducedAreaMeasure data) = 0 := by
  classical
  obtain ⟨indices, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun center : S => (extChartAt (𝓡 2) center).source)
    (fun center => isOpen_extChartAt_source center) (by
      intro point _
      exact mem_iUnion.mpr ⟨point, mem_extChartAt_source point⟩)
  have hfiniteCover : (univ : Set S) ⊆ ⋃ center : indices, (extChartAt (𝓡 2) center.val).source := by
    intro point hpoint
    obtain ⟨center, hcenter, hsource⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hsource⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 2) isClosed_univ (fun center : indices => (extChartAt (𝓡 2) center.val).source)
    (fun center => isOpen_extChartAt_source center.val) hfiniteCover
  have hsum (point : S) : ∑ center, partition center point = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (mem_univ point)
  rw [← surface.sum_integral_surfaceGreenIntegrand data
    (fun center => (partition center : S → ℝ)) (fun center => (partition center).contMDiff)
    function hfunction hsum]
  apply Finset.sum_eq_zero
  intro center _
  exact surface.integral_surfaceGreenIntegrand_of_support_in_chart data center.val function
    (partition center) hfunction (partition center).contMDiff
    ((isClosed_tsupport (partition center)).isCompact) (hsubordinate center)

end

end JSPPenrose.EmbeddedSurface
