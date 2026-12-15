module

public import JSPPenrose.FiniteJangFlux
public import JSPPenrose.IntrinsicJangSourceHolder
public import JSPPenrose.IntrinsicViscousJangLocal
public import JSPPenrose.IntrinsicH1CoordinatePartials
public import JSPPenrose.CoordinateRepresentativeAE
public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.WeakDivergenceRealization

/-!
The original completed viscous Jang equation determines the pointwise
interior equation of its C2 representative. The source, gradient and
coordinate measure all retain their original completion identities.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousClassicalMeasurableSpace : MeasurableSpace M := borel M
local instance viscousClassicalBorelSpace : BorelSpace M := ⟨rfl⟩

namespace SmoothCoordinateChart

private theorem jangTensorTrace_eq_coordinateSource
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    data.jangTensorTrace data.secondFundamentalForm function (chart.chart.symm point) =
      chart.jangCoordinateTensorSource data point (gradient (function ∘ chart.chart.symm) point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have h := chart.graphTrace_gradient_eq_jangCoordinateTensorSource data function hpoint hfunction
  simpa only [Jang.graphTrace, SmoothInitialData.jangTensorTrace, SmoothInitialData.intrinsicTrace,
    SmoothInitialData.jangWeight, Jang.graphWeight, data.tangentNorm_eq_bundle_norm] using h

theorem classical_viscous_jang_equation_of_completed_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball center radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball center radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball center radius)) ≤ measureBound • data.volume)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball center radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball center radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)]
        (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    (viscosity parameter : ℝ)
    (hequation : ∀ test : ManifoldMixedGraph.IntrinsicH1 data domain hcompact,
      ManifoldMixedGraph.IntrinsicH1.jangFluxFunctional data hcompact function test +
        viscosity * ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact function test +
        parameter * inner ℝ (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function)
          (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test) =
        -inner ℝ (ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function)
          (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test))
    (representative : M → ℝ)
    (hC2 : ∀ point ∈ ball center radius,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (chart.chart.symm point))
    (hrepresentative : representative ∘ chart.chart.symm
      =ᵐ[volume.restrict (ball center radius)] localGraph function 0) :
    ∀ point ∈ ball center radius,
      data.regularizedJang data.secondFundamentalForm parameter representative (chart.chart.symm point) +
        viscosity * data.laplacian representative (chart.chart.symm point) = 0 := by
  classical
  let region : Opens SpatialPoint := ⟨ball center radius, isOpen_ball⟩
  let scalar := representative ∘ chart.chart.symm
  let flux : SpatialPoint → CartesianPoint := fun point index =>
    chart.jangCoordinateFlux data viscosity point (gradient scalar point) index
  let source : SpatialPoint → ℝ := fun point => chart.volumeDensity data point *
    (-chart.jangCoordinateTensorSource data point (gradient scalar point) - parameter * scalar point)
  have hballTarget : (region : Set SpatialPoint) ⊆ chart.chart.target :=
    ball_subset_closedBall.trans htarget
  have hscalar : ContDiffOn ℝ 2 scalar region := fun point hpoint =>
    (chart.scalar_contDiffAt_of_contMDiffAt_two representative (hballTarget hpoint)
      (hC2 point hpoint)).contDiffWithinAt
  have hcomponents := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 region.isOpen
    (localGraph function) (hgraph function) scalar (hscalar.of_le (by norm_num)) hrepresentative.symm
  have hgradient : ManifoldMixedGraph.coordinateGradientMap region (localGraph function)
      =ᵐ[volume.restrict region] gradient scalar := by
    filter_upwards [ManifoldMixedGraph.coordinateGradientMap_ae region (localGraph function),
      ae_all_iff.mpr hcomponents] with point hmap hpoint
    rw [hmap]
    ext direction
    exact (hpoint direction).trans (gradient_coordinate_apply scalar point direction).symm
  have htensor := chart.jangTensorSource_coordinate_ae data hcompact center radius hballTarget hinside
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue function
  obtain ⟨forcing, hforcing, hlocal⟩ :=
    ManifoldMixedGraph.IntrinsicH1.exists_local_viscous_jang_equation data hcompact chart hinterior
      center radius hradius htarget hinside inverse hinverse hinverseEq measureBound hmeasureBound
      hdomination localGraph hgraph hvalue viscosity parameter function hequation
  have hscalarValue : scalar =ᵐ[volume.restrict region]
      (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    Filter.EventuallyEq.trans hrepresentative (hvalue function)
  have hforcingSource : (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region] source := by
    filter_upwards [hforcing, htensor, hgradient, hscalarValue]
      with point hforcingPoint htensorPoint hgradientPoint hvaluePoint
    dsimp only [source, scalar, Function.comp_apply] at hvaluePoint ⊢
    erw [hforcingPoint, htensorPoint, hgradientPoint, ← hvaluePoint]
  have hfluxAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 1 flux point :=
    chart.jangCoordinateFlux_contDiffAt_one_of_contMDiffAt_two data representative viscosity
      (hballTarget hpoint) (hC2 point hpoint)
  have hfluxOn : ContDiffOn ℝ 1 flux region := fun point hpoint =>
    (hfluxAt point hpoint).contDiffWithinAt
  have hsourceContinuous : ContinuousOn source region := by
    have hgradientContinuous : ContinuousOn (gradient scalar) region :=
      (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
        (hscalar.continuousOn_fderiv_of_isOpen region.isOpen (by norm_num))
    have htensorContinuous : ContinuousOn
        (fun point => chart.jangCoordinateTensorSource data point (gradient scalar point)) region := by
      intro point hpoint
      exact ((chart.jangCoordinateTensorSource_contDiffAt data point (gradient scalar point)
        (hballTarget hpoint)).continuousAt.comp (f:=fun y => (y,gradient scalar y))
          (continuousAt_id.prodMk (hgradientContinuous.continuousAt
            (region.isOpen.mem_nhds hpoint)))).continuousWithinAt
    exact ((chart.volumeDensity_continuousOn data).mono hballTarget).mul
      (htensorContinuous.neg.sub (continuousOn_const.mul hscalar.continuousOn))
  let derivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ :=
    fun index => fderiv ℝ (fun point => flux point index)
  have hweakDerivative (index : SpatialIndex) :
      EllipticPdes.HasWeakFDerivOn region (fun point => flux point index) (derivative index) volume :=
    EllipticPdes.hasWeakFDerivOn_fderiv (contDiffOn_pi.mp hfluxOn index)
  have hwholeEquation (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hcompactTest : HasCompactSupport test) (hsupport : tsupport test ⊆ region) :
      (∑ index, ∫ point, flux point index * partialD index test point) =
        ∫ point, source point * test point := by
    have hterm (index : SpatialIndex) :
        Integrable (fun point => flux point index * partialD index test point) volume := by
      have h := (hweakDerivative index 0).locallyIntegrableOn_fun.integrable_smul_of_tsupport_subset
        ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hcompactTest.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single index 1))
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single index 1)).trans hsupport)
      simpa only [partialD, smul_eq_mul, mul_comm] using h
    rw [← integral_finsetSum _ (fun index _ => hterm index)]
    have hinner (point : SpatialPoint) : (∑ index, flux point index * partialD index test point) =
        inner ℝ (chart.jangCoordinateFlux data viscosity point (gradient scalar point)) (gradient test point) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      apply Finset.sum_congr rfl
      intro index _
      rw [gradient_coordinate_apply]
      rfl
    rw [show (fun point => ∑ index, flux point index * partialD index test point) =
      (fun point => inner ℝ (chart.jangCoordinateFlux data viscosity point (gradient scalar point))
        (gradient test point)) from funext hinner]
    have hzeroLeft (point : SpatialPoint) (hpoint : point ∉ region) :
        inner ℝ (chart.jangCoordinateFlux data viscosity point (gradient scalar point))
          (gradient test point) = 0 := by
      have hzero := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (hsupport h))
      simp only [gradient, hzero, map_zero, inner_zero_right]
    have hzeroRight (point : SpatialPoint) (hpoint : point ∉ region) : source point * test point = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h)), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroLeft,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroRight]
    calc
      _ = ∫ point in region, inner ℝ
          (chart.jangCoordinateFlux data viscosity point
            (ManifoldMixedGraph.coordinateGradientMap region (localGraph function) point))
          (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        rw [hpoint]
      _ = ∫ point in region, forcing point * test point := hlocal test ⟨htest, hcompactTest, hsupport⟩
      _ = ∫ point in region, source point * test point := by
        apply integral_congr_ae
        filter_upwards [hforcingSource] with point hpoint
        rw [hpoint]
  have hdivergence := strong_divergence_of_weak_flux region (fun index point => flux point index)
    derivative hweakDerivative source
    (hsourceContinuous.locallyIntegrableOn region.isOpen.measurableSet) hwholeEquation
  have hsum (point : SpatialPoint) (hpoint : point ∈ region) :
      (∑ index, derivative index point (EuclideanSpace.single index 1)) = spatialDivergence flux point := by
    simpa only [derivative, partialDerivative, spatialDirection] using
      (spatialDivergence_eq_sum_partial ((hfluxAt point hpoint).differentiableAt (by norm_num))).symm
  have hdivergenceAE : spatialDivergence flux =ᵐ[volume.restrict region] fun point => -source point := by
    filter_upwards [hdivergence, ae_restrict_mem region.isOpen.measurableSet] with point hpoint hmember
    rwa [hsum point hmember] at hpoint
  have hdivergenceContinuous : ContinuousOn (spatialDivergence flux) region := by
    apply continuousOn_finsetSum Finset.univ
    intro index _
    exact (continuous_apply index).comp_continuousOn
      ((hfluxOn.continuousOn_fderiv_of_isOpen region.isOpen le_rfl).clm_apply continuousOn_const)
  have hpointwise := Measure.eqOn_open_of_ae_eq hdivergenceAE region.isOpen
    hdivergenceContinuous hsourceContinuous.neg
  intro point hpoint
  have hbalance := hpointwise hpoint
  change spatialDivergence (fun other index => chart.jangCoordinateFlux data viscosity other
    (gradient (representative ∘ chart.chart.symm) other) index) point = -source point at hbalance
  rw [chart.spatialDivergence_jangCoordinateFlux_of_contMDiffAt_two data representative viscosity
    (hballTarget hpoint) (hC2 point hpoint)] at hbalance
  have htensorAt := chart.jangTensorTrace_eq_coordinateSource data representative
    (hballTarget hpoint) ((hC2 point hpoint).mdifferentiableAt (by norm_num))
  have hcancel : data.jangMeanCurvature representative (chart.chart.symm point) +
      viscosity * data.laplacian representative (chart.chart.symm point) =
        data.jangTensorTrace data.secondFundamentalForm representative (chart.chart.symm point) +
          parameter * representative (chart.chart.symm point) := by
    apply mul_left_cancel₀ (chart.volumeDensity_pos data (hballTarget hpoint)).ne'
    calc
      _ = -source point := hbalance
      _ = _ := by
        dsimp only [source, scalar, Function.comp_apply]
        rw [← htensorAt]
        ring
  unfold SmoothInitialData.regularizedJang
  linarith

end SmoothCoordinateChart

namespace ManifoldMixedGraph.IntrinsicH1

theorem classical_viscous_jang_equation_of_C2_representative
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (function : IntrinsicH1 data domain hcompact)
    (viscosity parameter : ℝ)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      jangFluxFunctional data hcompact function test + viscosity * dirichletForm data hcompact function test +
        parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test))
    (representative : M → ℝ)
    (hC2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (domain ∩ (𝓡∂ 3).interior M))
    (hvalue : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function) :
    ∀ point ∈ domain, (𝓡∂ 3).IsInteriorPoint point →
      data.regularizedJang data.secondFundamentalForm parameter representative point +
        viscosity * data.laplacian representative point = 0 := by
  classical
  intro point hpoint hinterior
  let chart := interiorSmoothCoordinateChart point
  let base := chart.chart point
  have hsource : point ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hchartInterior : ∀ other ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint other :=
    fun other hother => interiorEuclideanChart_source_subset_interior point hother
  obtain ⟨outerRadius, houterRadius, houterTarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, houterGraph,
      _hvalueClass, houterValue, _hweak, _constant, _hconstant, _hbound⟩ :=
    exists_interior_local_coordinate_map data hcompact point hinterior
  have hpreimage : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    (chart.chart.tendsto_symm hsource) (hopen.mem_nhds hpoint)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterRadius) hpreimage)
  have hclosedOuter : closedBall base radius ⊆ ball base outerRadius := fun other hother =>
    (hclosed hother).1
  have hsubset : ball base radius ⊆ ball base outerRadius := ball_subset_closedBall.trans hclosedOuter
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    hclosedOuter.trans (ball_subset_closedBall.trans houterTarget)
  have hinside (other : SpatialPoint) (hother : other ∈ ball base radius) :
      chart.chart.symm other ∈ domain := (hclosed (ball_subset_closedBall hother)).2
  let localGraph := (NonlinearEvans.localGraphRestriction isOpen_ball.measurableSet
    (ball base radius)).comp outerGraph
  have hgraph : ∀ value, localGraph value ∈ W12 (ball base radius) := fun value =>
    NonlinearEvans.localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) (houterGraph value)
  have hgraphValue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    exact Filter.EventuallyEq.trans (NonlinearEvans.localGraphRestriction_ae isOpen_ball.measurableSet
      isOpen_ball.measurableSet hsubset (outerGraph value) 0)
      (ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value))
  have hsmallInverse : EqOn inverse chart.chart.symm (ball base radius) :=
    fun other hother => hinverseEq other (hsubset hother)
  have hsmallDomination : Measure.map inverse (volume.restrict (ball base radius)) ≤
      measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  have hcoordinateValue : representative ∘ chart.chart.symm =ᵐ[volume.restrict (ball base radius)]
      (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm :=
    chart.intrinsic_ae_eq_in_coordinates data hchartInterior hopen.measurableSet isOpen_ball.measurableSet
      (ball_subset_closedBall.trans htarget) hinside hvalue
  have hinteriorOpen : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hlocalC2 (other : SpatialPoint) (hother : other ∈ ball base radius) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (chart.chart.symm other) :=
    hC2.contMDiffAt ((hopen.inter hinteriorOpen).mem_nhds
      ⟨hinside other hother, hchartInterior _ (chart.chart.map_target
        (htarget (ball_subset_closedBall hother)))⟩)
  have hinsideImage : chart.chart.symm '' ball base radius ⊆ domain := by
    rintro _ ⟨other, hother, rfl⟩
    exact hinside other hother
  have hidentity := chart.classical_viscous_jang_equation_of_completed_chart data hcompact hchartInterior
    base radius hradius htarget hinsideImage
    inverse hinverse hsmallInverse measureBound hmeasureBound hsmallDomination localGraph hgraph
    hgraphValue function viscosity parameter hequation representative hlocalC2
    (Filter.EventuallyEq.trans hcoordinateValue (hgraphValue function).symm)
    base (mem_ball_self hradius)
  simpa only [base, chart.chart.left_inv hsource] using hidentity

end ManifoldMixedGraph.IntrinsicH1

end

end JSPPenrose
