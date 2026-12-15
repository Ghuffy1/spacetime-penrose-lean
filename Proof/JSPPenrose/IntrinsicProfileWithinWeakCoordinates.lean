module

public import JSPPenrose.IntrinsicProfileWithinSourceCoordinates
public import JSPPenrose.IntrinsicProfileTestFlux
public import JSPPenrose.IntrinsicLocalSourceTest

/-! The finite-C1 prescribed weak profile equation gives the original coordinate equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileWithinWeakCoordinatesMeasurableSpace : MeasurableSpace M := borel M
local instance profileWithinWeakCoordinatesBorelSpace : BorelSpace M := ⟨rfl⟩

theorem profileWithin_weak_coordinate_equation
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomain : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : SpatialPoint) (radius : ℝ)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball center radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball center radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball center radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball center radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball center radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed prescribedRegion)
    (hcontinuous : Continuous prescribed)
    (viscosity capillarity : ℝ) (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hcontinuous function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function)
            (valueMap data hcompact test)) :
    ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point
          (coordinateGradientMap (ball center radius) (localGraph function) point)) (gradient test point)) +
        capillarity * (∫ point in ball center radius,
          chart.volumeDensity data point * localGraph function 0 point * test point) =
      ∫ point in ball center radius,
        metricProfileSource scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm)
          (fun other => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data other))
          (gradient (prescribed ∘ chart.chart.symm)) point
          (coordinateGradientMap (ball center radius) (localGraph function) point) * test point := by
  intro test htest
  have htestSmooth : ContDiff ℝ ∞ test := htest.contDiff
  have hsupport : HasCompactSupport test := htest.hasCompactSupport
  have htestBall : tsupport test ⊆ ball center radius := htest.tsupport_subset
  have htestDomain : chart.chart.symm '' tsupport test ⊆ domain :=
    (image_mono htestBall).trans hinside
  let testGenerator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htestSmooth hsupport
      (htestBall.trans (ball_subset_closedBall.trans htarget)) htestDomain
  have hvariational := hequation testGenerator
  have hflux := viscousProfileFlux_coordinateTest data hcompact chart hinterior center radius htarget
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue
    scale hscale prescribed hcontinuous viscosity test htestSmooth hsupport htestBall htestDomain function
  have hsource := chart.source_inner_coordinateTest data hcompact hinterior center radius htarget
    (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function)
    test htestSmooth hsupport htestBall htestDomain
  have hvalueTest := chart.source_inner_coordinateTest data hcompact hinterior center radius htarget
    (valueMap data hcompact function) test htestSmooth hsupport htestBall htestDomain
  have hsourceAE := chart.profileSourceWithin_coordinate_ae_on_open data hcompact
    prescribedRegion hprescribedRegion hdomain hdomainInterior scale hscale prescribed hprescribed
    (ball center radius) isOpen_ball (ball_subset_closedBall.trans htarget) hinside inverse hinverse hinverseEq
    measureBound hmeasureBound hdomination localGraph hgraph hvalue function
  have hsourceIntegral :
      (∫ point in ball center radius, chart.volumeDensity data point *
        profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function (chart.chart.symm point) * test point) =
      ∫ point in ball center radius,
        metricProfileSource scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm)
          (fun other => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data other))
          (gradient (prescribed ∘ chart.chart.symm)) point
          (coordinateGradientMap (ball center radius) (localGraph function) point) * test point := by
    apply integral_congr_ae
    filter_upwards [hsourceAE] with point hpoint
    rw [hpoint, chart.metricProfileSource_eq_density_profileCoordinateSource]
  have hvalueIntegral :
      (∫ point in ball center radius, chart.volumeDensity data point *
        valueMap data hcompact function (chart.chart.symm point) * test point) =
      ∫ point in ball center radius, chart.volumeDensity data point * localGraph function 0 point * test point := by
    apply integral_congr_ae
    filter_upwards [hvalue function] with point hpoint
    exact congrArg (fun value : ℝ => chart.volumeDensity data point * value * test point) hpoint.symm
  rw [hflux, hsource, hvalueTest, hsourceIntegral, hvalueIntegral] at hvariational
  exact hvariational

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
