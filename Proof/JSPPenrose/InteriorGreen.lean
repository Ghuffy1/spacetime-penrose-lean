module

public import JSPPenrose.CoordinateGreen
public import JSPPenrose.GreenPartitionCancellation
public import JSPPenrose.InteriorGeneratorGraph
public import JSPPenrose.LocalCoordinateIntegral
public import JSPPenrose.ScalarWeakForm

/-!
A smooth manifold test supported inside one interior chart has zero
integral of its scalar Green integrand. Its actual coordinate pullback
is extended by zero before Euclidean integration by parts is applied.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem SmoothInitialData.scalarGreenIntegrand_eq_zero_of_notMem_tsupport
    (data : SmoothInitialData M) (function test : M → ℝ) {point : M}
    (hpoint : point ∉ tsupport test) :
    data.scalarGreenIntegrand function test point = 0 := by
  have hderivative : mvfderiv (I := 𝓡∂ 3) test point = 0 := by
    rw [mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hpoint),
      mvfderiv_zero]
  simp only [SmoothInitialData.scalarGreenIntegrand, hderivative,
    ContinuousLinearMap.zero_apply, image_eq_zero_of_notMem_tsupport hpoint,
    zero_mul, add_zero]

namespace SmoothCoordinateChart

theorem integral_scalarGreenIntegrand_eq_zero
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ chart.chart.source) :
    (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) = 0 := by
  let coordinate : SpatialPoint → ℝ := ManifoldMixedGraph.zeroExtendedScalar chart test
  let coordinateIntegrand : SpatialPoint → ℝ := fun point =>
    (∑ index, partialDerivative index coordinate point *
      chart.scalarFlux data function point index) +
      coordinate point * Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateLaplacian (chart.metricInCoordinates data)
          (function ∘ chart.chart.symm) point
  have hcoordinate : ContDiff ℝ ∞ coordinate :=
    ManifoldMixedGraph.zeroExtendedScalar_contDiff chart test htest hsupport hsource
  have hcoordinateSupport : HasCompactSupport coordinate :=
    ManifoldMixedGraph.zeroExtendedScalar_hasCompactSupport chart test hsupport hsource
  have htarget : tsupport coordinate ⊆ chart.chart.target := by
    intro point hpoint
    obtain ⟨original, horiginal, rfl⟩ :=
      ManifoldMixedGraph.zeroExtendedScalar_tsupport_subset chart test hsupport hsource hpoint
    exact chart.chart.map_source (hsource horiginal)
  have hzeroCoordinate : (∫ point, coordinateIntegrand point) = 0 := by
    exact integral_coordinate_laplacian_test (chart.metricInCoordinates data)
      (function ∘ chart.chart.symm) coordinate (hcoordinate.of_le (by simp))
      hcoordinateSupport
      (fun point hpoint => chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (fun point hpoint => chart.scalar_contDiffAt_of_contMDiffAt_two function
        (htarget hpoint) ((hfunction _).of_le (by simp)))
      (fun point hpoint => (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos)
      (chart.metricInCoordinates_symmetric data)
  have hcoordinateZeroOutside : ∀ point, point ∉ chart.chart.target →
      coordinateIntegrand point = 0 := by
    intro point hpoint
    have houtside : point ∉ tsupport coordinate := fun h => hpoint (htarget h)
    change (∑ index, partialDerivative index coordinate point *
      chart.scalarFlux data function point index) +
      coordinate point * Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateLaplacian (chart.metricInCoordinates data)
          (function ∘ chart.chart.symm) point = 0
    simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      ContinuousLinearMap.zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport houtside, add_zero]
  have hcoordinateIdentity (point : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
      chart.volumeDensity data point *
        data.scalarGreenIntegrand function test (chart.chart.symm point) =
      coordinateIntegrand point := by
    have htestGerm : coordinate ∘ chart.chart =ᶠ[𝓝 (chart.chart.symm point)] test := by
      filter_upwards [chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)]
        with original horiginal
      exact ManifoldMixedGraph.zeroExtendedScalar_chart_apply chart test horiginal
    have hpairing := chart.test_scalarFlux_pairing data function coordinate hpoint
      (hfunction.mdifferentiableAt (by simp))
      (hcoordinate.differentiable (by simp) point)
    rw [mvfderiv_eq_of_eventuallyEq htestGerm] at hpairing
    have hvalue : coordinate point = test (chart.chart.symm point) :=
      ManifoldMixedGraph.zeroExtendedScalar_eq_on_target chart test hpoint
    change _ =
      (∑ index, partialDerivative index coordinate point *
        chart.scalarFlux data function point index) +
      coordinate point * Real.sqrt (chart.metricInCoordinates data point).det *
        coordinateLaplacian (chart.metricInCoordinates data)
          (function ∘ chart.chart.symm) point
    rw [hpairing, hvalue,
      ← chart.laplacian_eq_coordinates_of_contMDiffAt_two data function hpoint
        ((hfunction _).of_le (by simp))]
    change Real.sqrt (chart.metricInCoordinates data point).det *
        (mvfderiv (I := 𝓡∂ 3) test (chart.chart.symm point)
            (data.gradient function (chart.chart.symm point)) +
          test (chart.chart.symm point) * data.laplacian function (chart.chart.symm point)) = _
    ring
  have hmeasurable : AEStronglyMeasurable
      (data.scalarGreenIntegrand function test ∘ chart.chart.symm)
      (chart.coordinateVolume data) :=
    chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
      ((data.scalarGreenIntegrand_continuous hfunction htest).comp_continuousOn
        chart.chart.continuousOn_symm)
  have houtside : ∀ point, point ∉ chart.chart.source →
      data.scalarGreenIntegrand function test point = 0 := by
    intro point hpoint
    exact data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test
      (fun h => hpoint (hsource h))
  calc
    (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) =
        ∫ point in chart.chart.source,
          data.scalarGreenIntegrand function test point ∂data.volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtside).symm
    _ = ∫ point in chart.chart.source,
        (data.scalarGreenIntegrand function test ∘ chart.chart.symm)
          (chart.chart point) ∂data.volume := by
      apply setIntegral_congr_fun chart.chart.open_source.measurableSet
      intro point hpoint
      change data.scalarGreenIntegrand function test point =
        data.scalarGreenIntegrand function test (chart.chart.symm (chart.chart point))
      rw [chart.chart.left_inv hpoint]
    _ = ∫ point in chart.chart.target, chart.volumeDensity data point *
        data.scalarGreenIntegrand function test (chart.chart.symm point) :=
      chart.integral_volumeDensity data hinterior _ hmeasurable
    _ = ∫ point in chart.chart.target, coordinateIntegrand point :=
      setIntegral_congr_fun chart.chart.open_target.measurableSet hcoordinateIdentity
    _ = ∫ point, coordinateIntegrand point :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hcoordinateZeroOutside
    _ = 0 := hzeroCoordinate

theorem integral_scalarGreenIntegrand_on_compact_eq_zero
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test)
    (hsupport : HasCompactSupport test)
    (hsource : tsupport test ⊆ chart.chart.source)
    {region : Set M} (hcompact : IsCompact region) (hregion : tsupport test ⊆ region) :
    IntegrableOn (data.scalarGreenIntegrand function test) region data.volume ∧
      (∫ point in region, data.scalarGreenIntegrand function test point ∂data.volume) = 0 := by
  refine ⟨data.continuous_integrableOn_compact
    (data.scalarGreenIntegrand_continuous hfunction htest) hcompact, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint =>
    data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function test
      (fun h => hpoint (hregion h)))]
  exact chart.integral_scalarGreenIntegrand_eq_zero data hinterior function test
    hfunction htest hsupport hsource

end SmoothCoordinateChart

end

end JSPPenrose
