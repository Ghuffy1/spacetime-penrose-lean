module

public import JSPPenrose.IntrinsicProfileWeakCoordinates
public import JSPPenrose.LocalProfileZeroC1
public import JSPPenrose.IntrinsicLocalGradientMagnitude
public import JSPPenrose.SmoothPrescriptionInteriorC2

/-! The actual intrinsic zero-viscosity weak solution has local C1 representatives. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal NNReal
open EllipticPdes.Sobolev CoupledWarp NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance zeroProfileC1MeasurableSpace : MeasurableSpace M := borel M
local instance zeroProfileC1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem coordinate_gradient_bound_of_intrinsic_magnitude
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M) (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball base radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (lower : ℝ) (hlower : 0 < lower)
    (hcoercive : ∀ point ∈ ball base radius, ∀ vector : SpatialPoint,
      lower * ‖vector‖ ^ 2 ≤ inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector)
    (function : IntrinsicH1 data domain hcompact) (bound : ℝ) (hbound : 0 ≤ bound)
    (hmagnitude : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ bound) :
    ∀ᵐ point ∂volume.restrict (ball base radius),
      ‖vectorOfClasses (fun index => localGraph function index.succ) point‖ ≤ bound / Real.sqrt lower := by
  obtain ⟨magnitude, _hcontinuous, hmagnitudeMap, hformula⟩ :=
    exists_local_gradientMagnitude_identity data hcompact chart base radius hradius htarget inverse hinverse
      hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict (ball base radius)) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hpulled := hquasi.ae hmagnitude
  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
    (gradientMagnitude data hcompact function)
  rw [hmagnitudeMap function] at hpullback
  have hvector : coordinateGradientMap (ball base radius) (localGraph function)
      =ᵐ[volume.restrict (ball base radius)] vectorOfClasses (fun index => localGraph function index.succ) :=
    (coordinateGradientMap_ae _ _).trans (vectorOfClasses_ae _).symm
  filter_upwards [hformula function, hpullback, hpulled, hvector,
    ae_restrict_mem isOpen_ball.measurableSet] with point hformulaAt hpullbackAt hpulledAt hvectorAt hpoint
  let vector := vectorOfClasses (fun index => localGraph function index.succ) point
  have hmetricBound : RegularizedNorm.metricValue
      (coordinatePrincipal (chart.metricInCoordinates data) point) vector 0 ≤ bound := by
    have hformulaVector : magnitude function point = RegularizedNorm.metricValue
        (coordinatePrincipal (chart.metricInCoordinates data) point) vector 0 := by
      simpa only [hvectorAt] using hformulaAt
    rw [← hformulaVector, hpullbackAt]
    exact hpulledAt
  have hquadratic := hcoercive point hpoint vector
  have hnonnegative : 0 ≤ inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector :=
    (mul_nonneg hlower.le (sq_nonneg _)).trans hquadratic
  have hsquare : inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector ≤ bound ^ 2 := by
    have hsqrt : Real.sqrt (inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector) ≤ bound := by
      simpa only [RegularizedNorm.metricValue, zero_pow two_ne_zero, add_zero] using hmetricBound
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt hnonnegative] at h
  have hproduct : (Real.sqrt lower * ‖vector‖) ^ 2 ≤ bound ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlower.le]
    exact hquadratic.trans hsquare
  have hroot := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hbound).mp hproduct
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hlower)).mpr (by simpa only [mul_comm] using hroot)

theorem exists_interior_zero_profile_C1_representative
    (data : SmoothInitialData M) {domain : Set M} (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)
    (capillarity slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (function : IntrinsicH1 data domain hcompact)
    (valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalue : ∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ valueBound)
    (hslope : ∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ slopeBound)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSource data hcompact scale hscale prescribed hprescribed function)
            (valueMap data hcompact test)) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ∃ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative neighborhood ∧
        ContinuousOn representative neighborhood ∧
        representative =ᵐ[data.volume.restrict neighborhood] valueMap data hcompact function := by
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
  have hcoordinate := profile_weak_coordinate_equation data hcompact chart hchartInterior
    base radius htarget hinside inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall
    graphMap hgraph hgraphValue scale hscale prescribed hprescribed 0 capillarity function (by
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
  obtain ⟨scalar, hC1, hscalarValue, _hpartials, _hholder⟩ :=
    exists_local_zero_profile_C1_of_coordinate_weak_equation base radius hradius chart.chart.target
      chart.chart.open_target htarget (chart.metricInCoordinates data) (chart.tensorInCoordinates data)
      (prescribed ∘ chart.chart.symm)
      (fun point hpoint => chart.metricInCoordinates_contDiffAt data hpoint)
      (fun point hpoint => chart.tensorInCoordinates_contDiffAt data hpoint)
      (fun point hpoint => (chart.scalar_contDiffAt prescribed hprescribed hpoint).of_le (by norm_num))
      (fun point hpoint => chart.metricInCoordinates_posDef data hpoint)
      scale hscale capillarity (slopeBound / Real.sqrt metricLower)
      (div_nonneg hslopeBound (Real.sqrt_nonneg _)) (graphMap function) (hgraph function)
      valueBound hvalueBound hlocalValue hcoordinateSlope hlocalEquation
  have hlocalRadius : 0 < radius / 8 := by positivity
  have hsmall : ball base (radius / 8) ⊆ ball base radius := ball_subset_ball (by linarith)
  have hscalarAE : scalar =ᵐ[volume.restrict (ball base (radius / 8))]
      (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    hscalarValue.trans (ae_restrict_of_ae_restrict_of_subset hsmall (hgraphValue function))
  obtain ⟨neighborhood, hneighborhood, hmember, hdomain, hsmooth, hcontinuous, hequal⟩ :=
    chart.exists_intrinsic_neighborhood_of_coordinate_representative data hchartInterior isOpen_ball
      (fun point hpoint => hinside (mem_image_of_mem _ (hsmall hpoint)))
      hcenterSource (mem_ball_self hlocalRadius) 1 (by norm_num)
      (valueMap data hcompact function) scalar hC1 hscalarAE
  exact ⟨neighborhood, hneighborhood, hmember, hdomain, scalar ∘ chart.chart,
    hsmooth, hcontinuous, hequal⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
