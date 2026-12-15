module

public import JSPPenrose.CoordinateDriftIntegral
public import JSPPenrose.MeasurableCoordinateScalarIntegral
public import JSPPenrose.ContinuousWeightedCoordinateForm

/-! The original mixed equation with a measurable bulk source gives its interior coordinate equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open ManifoldMixedGraph EllipticPdes.Sobolev
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance measurableWeightedEquationMeasurableSpace : MeasurableSpace M := borel M
local instance measurableWeightedEquationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem measurable_weighted_drift_coordinate_equation
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (region compact : Set SpatialPoint) (hregion : MeasurableSet region)
    (hcompactRegion : IsCompact compact) (hsubset : region ⊆ compact)
    (htarget : compact ⊆ chart.chart.target)
    (hmatrix : ContinuousOn (chart.weightedPrincipal data coefficient.tensor coefficient.weight) compact)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hpartial : ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
      (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] partialD direction
          ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm))
    (source : M → ℝ)
    (hsource : AEStronglyMeasurable (source ∘ chart.chart.symm) (volume.restrict region))
    (drift : SpatialVectorField M)
    (hdrift : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point)
    (boundaryLoad : M → ℝ) (value : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : EnergyGenerator data domain hcompact,
      coefficient.form hcompact value test =
        -(∫ point in domain, source point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (drift point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
          boundaryLoad point ∂data.surfaceAreaMeasure)) :
    ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      chart.chart.symm '' tsupport test ⊆ domain →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        ∫ point in region, chart.weightedPrincipal data coefficient.tensor coefficient.weight point row column *
          localGraph value row.succ point * partialD column test point) +
        (∫ point in region, inner ℝ (chart.weightedDrift data drift point) (gradient test point)) =
        -(∫ point in region, chart.weightedSource data source point * test point) := by
  intro test htest hdomain
  have htestTarget : tsupport test ⊆ chart.chart.target := htest.2.2.trans (hsubset.trans htarget)
  let generator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest.1 htest.2.1 htestTarget hdomain
  have hform := chart.continuousWeightedForm_open_coordinateTest data hcompact hinterior coefficient
    region compact hregion hcompactRegion hsubset htarget hmatrix localGraph hpartial
    test htest.1 htest.2.1 htest.2.2 hdomain value
  have hscalar := chart.measurable_integral_source_coordinateTest data domain hinterior source
    region hregion (hsubset.trans htarget) hsource test htest.1 htest.2.1 htest.2.2 hdomain
  have hvector := chart.integral_drift_coordinateTest data domain hopen hinterior drift hdrift
    region (hsubset.trans htarget) test htest.1 htest.2.1 htest.2.2 hdomain
  have hboundary : (∫ point in (𝓡∂ 3).boundary M,
      chart.coordinateTestLift test point * boundaryLoad point ∂data.surfaceAreaMeasure) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro point hp
    have houtside : point ∉ tsupport (chart.coordinateTestLift test) := by
      intro hs
      obtain ⟨coordinate, hcoordinate, hequal⟩ :=
        chart.coordinateTestLift_tsupport_subset test htest.2.1 htestTarget hs
      have hsourcePoint : point ∈ chart.chart.source := by
        rw [← hequal]
        exact chart.chart.map_target (htestTarget hcoordinate)
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp
        (hinterior point hsourcePoint) hp
    rw [image_eq_zero_of_notMem_tsupport houtside, zero_mul]
  have hweak := hequation generator
  change coefficient.form hcompact value generator =
    -(∫ point in domain, source point * chart.coordinateTestLift test point ∂data.volume) -
    (∫ point in domain, data.metric.inner point (drift point)
      (data.gradient (chart.coordinateTestLift test) point) ∂data.volume) -
    (∫ point in (𝓡∂ 3).boundary M,
      chart.coordinateTestLift test point * boundaryLoad point ∂data.surfaceAreaMeasure) at hweak
  rw [hscalar, hvector, hboundary, sub_zero] at hweak
  change coefficient.form hcompact value generator = _ at hform
  linarith only [hweak, hform]

end

end JSPPenrose.SmoothCoordinateChart
