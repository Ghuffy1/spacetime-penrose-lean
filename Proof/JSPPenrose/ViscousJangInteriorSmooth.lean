module

public import JSPPenrose.IntrinsicJangInteriorSmooth
public import JSPPenrose.ViscousJangC1Existence
public import JSPPenrose.CoordinateRepresentativeAE
public import Mathlib.Tactic.FinCases

/-!
The fixed positive-viscosity weak solution has a smooth representative on
the manifold interior. The existing representative is retained through
continuous almost-everywhere uniqueness.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousInteriorSmoothMeasurableSpace : MeasurableSpace M := borel M
local instance viscousInteriorSmoothBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem gradient_holder_of_component_bounds
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) (hradiusSmall : radius ≤ 1 / 2)
    (scalar : SpatialPoint → ℝ)
    (hcomponents : ∀ direction : SpatialIndex, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
      ∀ first ∈ ball center radius, ∀ second ∈ ball center radius,
        |partialD direction scalar second - partialD direction scalar first| ≤
          constant * dist second first ^ exponent) :
    ∃ constant exponent : ℝ≥0, 0 < exponent ∧ exponent ≤ 1 ∧
      HolderOnWith constant exponent
        (fun point => WithLp.toLp 2 (fun direction => partialD direction scalar point))
        (ball center radius) := by
  choose exponent hexponent constant hconstant hbound using hcomponents
  let beta := min 1 (min (exponent 0) (min (exponent 1) (exponent 2)))
  have hbeta : 0 < beta := lt_min zero_lt_one
    (lt_min (hexponent 0) (lt_min (hexponent 1) (hexponent 2)))
  have hbetaOne : beta ≤ 1 := min_le_left _ _
  have hbetaComponent (direction : SpatialIndex) : beta ≤ exponent direction := by
    dsimp only [beta]
    fin_cases direction
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let bound : ℝ≥0 := NNReal.mk (∑ direction, constant direction)
    (Finset.sum_nonneg (fun direction _ => hconstant direction))
  let power : ℝ≥0 := NNReal.mk beta hbeta.le
  let field := fun point => WithLp.toLp 2 (fun direction => partialD direction scalar point)
  refine ⟨bound, power, hbeta, hbetaOne, ?_⟩
  have hnorm (first second : SpatialPoint) (hfirst : first ∈ ball center radius)
      (hsecond : second ∈ ball center radius) :
      ‖field first - field second‖ ≤ (bound : ℝ) * dist first second ^ beta := by
    have hdistance : dist first second ≤ 1 := by
      have htriangle := dist_triangle first center second
      rw [dist_comm center second] at htriangle
      have hf : dist first center < radius := hfirst
      have hs : dist second center < radius := hsecond
      linarith
    have hrepr : field first - field second = ∑ direction : SpatialIndex,
        (field first - field second) direction • EuclideanSpace.single direction (1 : ℝ) := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun SpatialIndex ℝ).sum_repr (field first - field second)).symm
    rw [hrepr]
    calc
      _ ≤ ∑ direction : SpatialIndex,
          ‖(field first - field second) direction • EuclideanSpace.single direction (1 : ℝ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ direction : SpatialIndex, constant direction * dist first second ^ beta := by
        apply Finset.sum_le_sum
        intro direction _
        simp only [norm_smul, Real.norm_eq_abs, PiLp.sub_apply, field, PiLp.toLp_apply,
          EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
        exact (hbound direction second hsecond first hfirst).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hdistance hbeta.le
              (hbetaComponent direction)) (hconstant direction))
      _ = (bound : ℝ) * dist first second ^ beta := by
        exact (Finset.sum_mul _ _ _).symm
  intro first hfirst second hsecond
  calc
    edist (field first) (field second) = ENNReal.ofReal ‖field first - field second‖ := by
      rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal ((bound : ℝ) * dist first second ^ beta) :=
      ENNReal.ofReal_le_ofReal (hnorm first second hfirst hsecond)
    _ = (bound : ℝ≥0∞) * edist first second ^ (power : ℝ) := by
      rw [ENNReal.ofReal_mul bound.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg power.coe_nonneg]
      rfl

theorem contMDiffAt_infty_of_viscous_jang_solution
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (function : IntrinsicH1 data domain hcompact)
    (viscosity parameter : ℝ) (hviscosity : 0 < viscosity)
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalueBoundAE : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ valueBound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test))
    (representative : M → ℝ)
    (hcontinuous : ContinuousOn representative (domain ∩ (𝓡∂ 3).interior M))
    (hrepresentative : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function) :
    ∀ point ∈ domain ∩ (𝓡∂ 3).interior M,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative point := by
  intro center hcenter
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hcenter.2
  have hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨outerRadius, houterRadius, houterTarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, houterGraph, _, houterValue, _, _⟩ :=
    exists_interior_local_coordinate_map data hcompact center hcenter.2
  have hdomainNhds : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    chart.chart.tendsto_symm hcenterSource (hopen.mem_nhds hcenter.1)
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
  obtain ⟨forcing, hforcing, hlocal⟩ := exists_local_viscous_jang_equation data hcompact chart hinterior
    base radius hradius htarget hinside inverse hinverse hinverseSmall measureBound hmeasureBound
    hmeasureSmall graphMap hgraph hgraphValue viscosity parameter function hequation
  obtain ⟨sourceBound, hsourceBound, hsource⟩ := chart.exists_coordinate_viscous_source_bound data
    hinterior hcompact base radius htarget function parameter valueBound hvalueBound hvalueBoundAE forcing hforcing
  have hlocalEquation (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
      (∫ point in ball base radius, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graphMap function index.succ) point)) (gradient test point)) =
          ∫ point in ball base radius, forcing point * test point := by
    refine (integral_congr_ae ?_).trans (hlocal test htest)
    filter_upwards [coordinateGradientMap_ae (ball base radius) (graphMap function),
      vectorOfClasses_ae (fun index => graphMap function index.succ)] with point hfirst hsecond
    rw [hsecond, hfirst]
  obtain ⟨localRadius, hlocalRadius, hlocalSubset, scalar, hscalar, hscalarValue, hpartials, hholder⟩ :=
    chart.exists_local_C1_jang_representative data base radius (radius / 2)
      (half_pos hradius) (by linarith) htarget viscosity hviscosity (graphMap function)
      (hgraph function) forcing sourceBound hsourceBound hsource hlocalEquation base
      (mem_ball_self (half_pos hradius))
  let smallRadius := min (localRadius / 2) (1 / 2)
  have hsmallRadius : 0 < smallRadius := lt_min (half_pos hlocalRadius) (by norm_num)
  have hsmallLocal : smallRadius < localRadius :=
    (min_le_left _ _).trans_lt (half_lt_self hlocalRadius)
  have hsmallHalf : smallRadius ≤ 1 / 2 := min_le_right _ _
  have hsmallSubset : ball base smallRadius ⊆ ball base radius :=
    (ball_subset_ball hsmallLocal.le).trans hlocalSubset
  have hsmallClosed : closedBall base smallRadius ⊆ chart.chart.target :=
    (closedBall_subset_ball hsmallLocal).trans (hlocalSubset.trans (ball_subset_closedBall.trans htarget))
  let smallGraph := (localGraphRestriction isOpen_ball.measurableSet (ball base smallRadius)).comp graphMap
  have hsmallGraph : ∀ value, smallGraph value ∈ W12 (ball base smallRadius) :=
    fun value => localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsmallSubset (graphMap value) (hgraph value)
  have hsmallComponents (value : IntrinsicH1 data domain hcompact) (index : Fin 4) :
      (smallGraph value index : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base smallRadius)]
        graphMap value index :=
    localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hsmallSubset (graphMap value) index
  have hsmallValue : ∀ value, (smallGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base smallRadius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm :=
    fun value => (hsmallComponents value 0).trans
      (ae_restrict_of_ae_restrict_of_subset hsmallSubset (hgraphValue value))
  have hscalarSmall : ContDiffOn ℝ 1 scalar (ball base smallRadius) := hscalar.mono (ball_subset_ball hsmallLocal.le)
  have hscalarSmallValue : scalar =ᵐ[volume.restrict (ball base smallRadius)] smallGraph function 0 :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsmallLocal.le) hscalarValue)
      (hsmallComponents function 0).symm
  obtain ⟨constant, exponent, hexponent, hexponentOne, hgradient⟩ :=
    gradient_holder_of_component_bounds base hsmallRadius hsmallHalf scalar
      (fun direction => by
        obtain ⟨power, hpower, bound, hbound, hestimate⟩ := hholder direction
        exact ⟨power, hpower, bound, hbound, fun first hf second hs =>
          hestimate first (ball_subset_ball hsmallLocal.le hf) second (ball_subset_ball hsmallLocal.le hs)⟩)
  let gradientField := fun point => WithLp.toLp 2 (fun direction => partialD direction scalar point)
  have hgradientAE : gradientField =ᵐ[volume.restrict (ball base smallRadius)]
      coordinateGradientMap (ball base smallRadius) (smallGraph function) := by
    filter_upwards [coordinateGradientMap_ae (ball base smallRadius) (smallGraph function),
      ae_all_iff.mpr (fun direction =>
        Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsmallLocal.le) (hpartials direction))
          (hsmallComponents function direction.succ).symm)] with point hcoordinate hentries
    rw [hcoordinate]
    ext direction
    simpa only [gradientField, PiLp.toLp_apply] using hentries direction
  have hscalarSmoothAt : ContDiffAt ℝ ∞ scalar base :=
    chart.contDiffAt_infty_of_completed_jang_gradient
    data hcompact hinterior base hsmallRadius hsmallClosed
    ((image_mono hsmallSubset).trans hinside) inverse hinverse
    (fun point hpoint => hinverseSmall (hsmallSubset hpoint)) measureBound hmeasureBound
    ((Measure.map_mono (Measure.restrict_mono_set volume hsmallSubset) hinverse).trans hmeasureSmall)
    smallGraph hsmallGraph hsmallValue function viscosity parameter hviscosity hequation scalar
    hscalarSmall hscalarSmallValue gradientField constant exponent hexponent hexponentOne hgradient hgradientAE
  let neighborhood := chart.representativeNeighborhood (ball base smallRadius)
  have hneighborhood : IsOpen neighborhood := chart.isOpen_representativeNeighborhood isOpen_ball
  have hmember : center ∈ neighborhood := ⟨hcenterSource, mem_ball_self hsmallRadius⟩
  have hneighborhoodDomain : neighborhood ⊆ domain ∩ (𝓡∂ 3).interior M := by
    intro point hpoint
    have hdomain := hinside ⟨chart.chart point, hsmallSubset hpoint.2, chart.chart.left_inv hpoint.1⟩
    exact ⟨hdomain, hinterior point hpoint.1⟩
  have hlocalAE : scalar ∘ chart.chart =ᵐ[data.volume.restrict neighborhood] valueMap data hcompact function :=
    chart.representative_ae_on_intrinsic_neighborhood data hinterior isOpen_ball
      (valueMap data hcompact function) scalar (hscalarSmallValue.trans (hsmallValue function))
  have hlocalContinuous : ContinuousOn (scalar ∘ chart.chart) neighborhood :=
    (chart.representative_contMDiffOn_intrinsic_neighborhood isOpen_ball 1 (by simp) scalar hscalarSmall).continuousOn
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have hequal : EqOn representative (scalar ∘ chart.chart) neighborhood :=
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (fun point hp => (hneighborhoodDomain hp).1) hrepresentative)
        hlocalAE.symm) hneighborhood (hcontinuous.mono hneighborhoodDomain) hlocalContinuous
  have hscalarSmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (scalar ∘ chart.chart) center :=
    hscalarSmoothAt.comp_contMDiffAt
      (((chart.chart_smooth center hcenterSource).contMDiffAt
        (chart.chart.open_source.mem_nhds hcenterSource)).of_le (by simp))
  have hrepresentativeSmooth := hscalarSmooth.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hneighborhood.mem_nhds hmember) hequal)
  exact hrepresentativeSmooth

theorem exists_viscous_jang_interior_smooth_solution
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain)) :
    ∃ bound ≥ (0 : ℝ), ∀ viscosity parameter : ℝ, 0 < viscosity → 0 < parameter →
      ∃ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test +
            parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
              -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test)) ∧
        (∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ bound / parameter) ∧
        ∃ representative : M → ℝ,
          ContinuousOn representative (domain ∩ (𝓡∂ 3).interior M) ∧
          (∀ point ∈ domain ∩ (𝓡∂ 3).interior M,
            ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative point) ∧
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative (domain ∩ (𝓡∂ 3).interior M) ∧
          representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function ∧
          ∀ point ∈ domain ∩ (𝓡∂ 3).interior M, |representative point| ≤ bound / parameter := by
  obtain ⟨bound, hbound, hsolutions⟩ := exists_viscous_jang_C1_solution data endChart hopen hcompact
  refine ⟨bound, hbound, ?_⟩
  intro viscosity parameter hviscosity hparameter
  obtain ⟨function, hequation, hvalue, representative, hcontinuous, _, hequal, hboundPointwise⟩ :=
    hsolutions viscosity parameter hviscosity hparameter
  have hsmooth := contMDiffAt_infty_of_viscous_jang_solution
    data hopen hcompact function viscosity parameter hviscosity
    (bound / parameter) (div_nonneg hbound hparameter.le) hvalue hequation representative hcontinuous hequal
  exact ⟨function, hequation, hvalue, representative, hcontinuous, hsmooth,
    (fun point hpoint => (hsmooth point hpoint).contMDiffWithinAt), hequal, hboundPointwise⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
