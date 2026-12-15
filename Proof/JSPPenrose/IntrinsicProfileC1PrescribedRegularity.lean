module

public import JSPPenrose.IntrinsicProfileWithinWeakCoordinates
public import JSPPenrose.IntrinsicProfileZeroC1
public import JSPPenrose.InteriorMetricWeakModel

/-! The original zero-viscosity weak solution with C1 prescribed data has a local C1 representative. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev CoupledWarp NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance prescribedProfileC1MeasurableSpace : MeasurableSpace M := borel M
local instance prescribedProfileC1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_interior_C1_prescribed_profile_representative
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomainRegion : closure domain ⊆ prescribedRegion)
    (hdomainInterior : domain ⊆ interior prescribedRegion)
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (capillarity slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (function : IntrinsicH1 data domain hcompact)
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalue : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ valueBound)
    (hslope : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ slopeBound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomainRegion scale hscale prescribed hprescribed.contMDiffOn function)
            (valueMap data hcompact test)) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ∃ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative neighborhood ∧
        ContinuousOn representative neighborhood ∧
        representative =ᵐ[data.volume.restrict neighborhood] valueMap data hcompact function ∧
        ∃ chart : SmoothCoordinateChart M, ∃ radius > (0 : ℝ), ∃ scalar : SpatialPoint → ℝ,
          center ∈ chart.chart.source ∧
          ball (chart.chart center) radius ⊆ chart.chart.target ∧
          neighborhood = chart.representativeNeighborhood (ball (chart.chart center) radius) ∧
          EqOn representative (scalar ∘ chart.chart) neighborhood ∧
          ContDiffOn ℝ 1 scalar (ball (chart.chart center) radius) ∧
          ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
            ∀ x ∈ ball (chart.chart center) radius, ∀ y ∈ ball (chart.chart center) radius,
              |partialD direction scalar y - partialD direction scalar x| ≤
                constant * dist y x ^ exponent := by
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨outerRadius, houterRadius, houterTarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, houterGraph, _, houterValue, _, _⟩ :=
    exists_interior_local_coordinate_map data hcompact center hinterior
  have hdomainNhds : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    chart.chart.tendsto_symm hcenterSource (hopen.mem_nhds hcenter)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterRadius) hdomainNhds)
  have hsubset : ball base radius ⊆ ball base outerRadius :=
    fun point hpoint => (hclosed (ball_subset_closedBall hpoint)).1
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    fun point hpoint => houterTarget (ball_subset_closedBall (hclosed hpoint).1)
  have hinside : chart.chart.symm '' ball base radius ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hclosed (ball_subset_closedBall hpoint)).2
  let graphMap := (localGraphRestriction isOpen_ball.measurableSet (ball base radius)).comp outerGraph
  have hgraph : ∀ value, graphMap value ∈ W12 (ball base radius) :=
    fun value => localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) (houterGraph value)
  have hgraphValue : ∀ value, (graphMap value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    exact (localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset
      (outerGraph value) 0).trans (ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value))
  have hinverseSmall : EqOn inverse chart.chart.symm (ball base radius) :=
    fun point hpoint => hinverseEq point (hsubset hpoint)
  have hmeasureSmall : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  have hcoordinate := profileWithin_weak_coordinate_equation data hcompact
    prescribedRegion hprescribedRegion hdomainRegion hdomainInterior chart hchartInterior
    base radius htarget hinside inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall
    graphMap hgraph hgraphValue scale hscale prescribed hprescribed.contMDiffOn hprescribed.continuous 0 capillarity function (by
      intro test
      simpa only [zero_mul, add_zero] using hequation test)
  have hvector : coordinateGradientMap (ball base radius) (graphMap function)
      =ᵐ[volume.restrict (ball base radius)] vectorOfClasses (fun index => graphMap function index.succ) :=
    (coordinateGradientMap_ae _ _).trans (vectorOfClasses_ae _).symm
  have hlocalValue : ∀ᵐ point ∂volume.restrict (ball base radius), |graphMap function 0 point| ≤ valueBound := by
    have hq : QuasiMeasurePreserving inverse (volume.restrict (ball base radius)) data.volume :=
      ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmeasureSmall⟩
    filter_upwards [hgraphValue function, hq.ae hvalue, ae_restrict_mem isOpen_ball.measurableSet]
      with p he hp hm
    change |valueMap data hcompact function (inverse p)| ≤ valueBound at hp
    rw [hinverseSmall hm] at hp
    simpa only [he, Function.comp_apply] using hp
  have hlocalEquation (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
      (∫ point in ball base radius, inner ℝ
        (metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (fun other => Real.sqrt (chart.metricInCoordinates data other).det)
          (prescribed ∘ chart.chart.symm) 0 point
          (vectorOfClasses (fun index => graphMap function index.succ) point)) (gradient test point)) +
      capillarity * (∫ point in ball base radius,
        Real.sqrt (chart.metricInCoordinates data point).det * graphMap function 0 point * test point) =
      ∫ point in ball base radius, metricProfileSource scale hscale
        (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
        (fun other => Real.sqrt (chart.metricInCoordinates data other).det) (prescribed ∘ chart.chart.symm)
        (fun other => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data other))
        (gradient (prescribed ∘ chart.chart.symm)) point
        (vectorOfClasses (fun index => graphMap function index.succ) point) * test point := by
    have hleft : (∫ point in ball base radius, inner ℝ
        (metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) 0 point
          (coordinateGradientMap (ball base radius) (graphMap function) point)) (gradient test point)) =
        ∫ point in ball base radius, inner ℝ
          (metricViscousProfileFlux scale hscale
            (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
            (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) 0 point
            (vectorOfClasses (fun index => graphMap function index.succ) point)) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hvector] with point hpoint
      rw [hpoint]
    have hright : (∫ point in ball base radius, metricProfileSource scale hscale
        (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
        (chart.volumeDensity data) (prescribed ∘ chart.chart.symm)
        (fun other => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data other))
        (gradient (prescribed ∘ chart.chart.symm)) point
        (coordinateGradientMap (ball base radius) (graphMap function) point) * test point) =
        ∫ point in ball base radius, metricProfileSource scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm)
          (fun other => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data other))
          (gradient (prescribed ∘ chart.chart.symm)) point
          (vectorOfClasses (fun index => graphMap function index.succ) point) * test point := by
      apply integral_congr_ae
      filter_upwards [hvector] with point hpoint
      rw [hpoint]
    have h := hcoordinate test htest
    rw [hleft, hright] at h
    exact h
  obtain ⟨metricLower, hmetricLower, helliptic⟩ := chart.principal_uniformlyElliptic_on_compact
    data (closedBall base radius) (isCompact_closedBall base radius)
    ⟨base, mem_closedBall_self hradius.le⟩ htarget
  have hcoordinateSlope := coordinate_gradient_bound_of_intrinsic_magnitude data hcompact chart base radius hradius
    htarget inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall graphMap hgraph hgraphValue
    metricLower hmetricLower (fun point hpoint => helliptic.coercive point (ball_subset_closedBall hpoint))
    function slopeBound hslopeBound hslope
  obtain ⟨scalar, hC1, hscalarValue, hpartials, hholder⟩ :=
    exists_local_zero_profile_C1_of_coordinate_weak_equation base radius hradius chart.chart.target
      chart.chart.open_target htarget (chart.metricInCoordinates data) (chart.tensorInCoordinates data)
      (prescribed ∘ chart.chart.symm)
      (fun point hpoint => chart.metricInCoordinates_contDiffAt data hpoint)
      (fun point hpoint => chart.tensorInCoordinates_contDiffAt data hpoint)
      (fun point hpoint => chart.scalar_contDiffAt_of_contMDiffAt_one prescribed hpoint
        (hprescribed (chart.chart.symm point)))
      (fun point hpoint => chart.metricInCoordinates_posDef data hpoint)
      scale hscale capillarity (slopeBound / Real.sqrt metricLower)
      (div_nonneg hslopeBound (Real.sqrt_nonneg _)) (graphMap function) (hgraph function)
      valueBound hvalueBound hlocalValue hcoordinateSlope hlocalEquation
  have hlocalRadius : 0 < radius / 8 := by positivity
  have hsmall : ball base (radius / 8) ⊆ ball base radius := ball_subset_ball (by linarith)
  have hscalarAE : scalar =ᵐ[volume.restrict (ball base (radius / 8))]
      (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    hscalarValue.trans (ae_restrict_of_ae_restrict_of_subset hsmall (hgraphValue function))
  let neighborhood := chart.representativeNeighborhood (ball base (radius / 8))
  have hneighborhood : IsOpen neighborhood := chart.isOpen_representativeNeighborhood isOpen_ball
  have hmember : center ∈ neighborhood := ⟨hcenterSource, mem_ball_self hlocalRadius⟩
  have hdomain : neighborhood ⊆ domain := by
    intro point hpoint
    have h := hinside (mem_image_of_mem chart.chart.symm (hsmall hpoint.2))
    rwa [chart.chart.left_inv hpoint.1] at h
  have hsmooth := chart.representative_contMDiffOn_intrinsic_neighborhood
    isOpen_ball 1 (by norm_num) scalar hC1
  have hequal := chart.representative_ae_on_intrinsic_neighborhood data hchartInterior isOpen_ball
    (valueMap data hcompact function) scalar hscalarAE
  refine ⟨neighborhood, hneighborhood, hmember, hdomain, scalar ∘ chart.chart,
    hsmooth, hsmooth.continuousOn, hequal, chart, radius / 8, hlocalRadius, scalar, hcenterSource,
    hsmall.trans (ball_subset_closedBall.trans htarget), rfl,
    (fun _ _ => rfl), hC1, hholder⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
