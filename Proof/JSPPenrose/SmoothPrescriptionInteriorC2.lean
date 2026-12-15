module

public import JSPPenrose.LocalProfileC2
public import JSPPenrose.IntrinsicProfileWithinWeakCoordinates
public import JSPPenrose.IntrinsicProfileBounds
public import JSPPenrose.IntrinsicH1LocalCoordinates
public import JSPPenrose.CoordinateRepresentativeNeighborhood
public import JSPPenrose.ChartSecondFundamentalFormRegularity
public import JSPPenrose.ContinuousRepresentativeGluing

/-! The actual intrinsic profile solution has a C2 representative throughout the interior. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileC2MeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileC2BorelSpace : BorelSpace M := ⟨rfl⟩

theorem smooth_prescription_weak_capillary_interior_C2
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (D : Set M) (unique : UniqueMDiffOn (𝓡∂ 3) D) (inside : closure domain ⊆ D)
    (openInside : domain ⊆ interior D)
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcap : 0 < capillarity)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact D unique inside scale hscale prescribed
            ((hprescribed.of_le (by simp)).contMDiffOn) function)
            (valueMap data hcompact test)) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ∃ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative neighborhood ∧
        ContinuousOn representative neighborhood ∧
        representative =ᵐ[data.volume.restrict neighborhood] valueMap data hcompact function := by
  have hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed := hprescribed.of_le (by simp)
  obtain ⟨C,hC,hsource⟩ := exists_profileSourceWithin_ae_bound data hcompact D unique inside
    scale hscale prescribed hZ.contMDiffOn
  let valueBound := C / capillarity
  have hvalueBound : 0 ≤ valueBound := div_nonneg hC hcap.le
  have hvalue := profile_weak_abs_value_le data hcompact scale hscale prescribed hprescribed.continuous
    viscosity capillarity C hviscosity.le hcap hC function _ (hsource function) hequation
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
  have hcoordinate := profileWithin_weak_coordinate_equation data hcompact D unique inside openInside chart hchartInterior
    base radius htarget hinside inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall
    graphMap hgraph hgraphValue scale hscale prescribed hZ.contMDiffOn hprescribed.continuous viscosity capillarity function hequation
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
          (prescribed ∘ chart.chart.symm) viscosity point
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
          (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point
          (coordinateGradientMap (ball base radius) (graphMap function) point)) (gradient test point)) =
        ∫ point in ball base radius, inner ℝ
          (metricViscousProfileFlux scale hscale
            (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
            (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point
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
  obtain ⟨scalar, localRadius, hlocalRadius, hlocalOuter, hC2, hscalarValue, _hpartials⟩ :=
    exists_local_profile_C2_of_coordinate_weak_equation base radius hradius chart.chart.target
      chart.chart.open_target htarget (chart.metricInCoordinates data) (chart.tensorInCoordinates data)
      (prescribed ∘ chart.chart.symm)
      (fun point hpoint => chart.metricInCoordinates_contDiffAt data hpoint)
      (fun point hpoint => chart.tensorInCoordinates_contDiffAt data hpoint)
      (fun point hpoint => chart.scalar_contDiffAt prescribed hprescribed hpoint)
      (fun point hpoint => chart.metricInCoordinates_posDef data hpoint)
      scale hscale viscosity capillarity hviscosity (graphMap function) (hgraph function)
      valueBound hvalueBound hlocalValue hlocalEquation
  have hsmall : ball base localRadius ⊆ ball base radius := ball_subset_ball hlocalOuter.le
  have hscalarAE : scalar =ᵐ[volume.restrict (ball base localRadius)]
      (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    hscalarValue.trans (ae_restrict_of_ae_restrict_of_subset hsmall (hgraphValue function))
  obtain ⟨neighborhood, hneighborhood, hmember, hdomain, hsmooth, hcontinuous, hequal⟩ :=
    chart.exists_intrinsic_neighborhood_of_coordinate_representative data hchartInterior isOpen_ball
      (fun point hpoint => hinside (mem_image_of_mem _ (hsmall hpoint)))
      hcenterSource (mem_ball_self hlocalRadius) 2 (by norm_num)
      (valueMap data hcompact function) scalar hC2 hscalarAE
  exact ⟨neighborhood, hneighborhood, hmember, hdomain, scalar ∘ chart.chart,
    hsmooth, hcontinuous, hequal⟩

end
end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
