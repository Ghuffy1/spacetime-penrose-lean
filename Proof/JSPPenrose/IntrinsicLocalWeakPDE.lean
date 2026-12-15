module

public import JSPPenrose.IntrinsicLocalTestForm
public import JSPPenrose.IntrinsicLocalSourceTest
public import JSPPenrose.IntrinsicH1LocalCoordinates
public import EllipticPdes.Regularity.Local.WeakSolution
public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Extension.Basic

/-!
The actual intrinsic variational equation gives the density-weighted
coordinate weak equation on each interior ball. The nonlinear source
is identified using continuity from the smooth generators. Finite L2
products justify the two finite sum and integral exchanges.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal
  RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicLocalPDEMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicLocalPDEBorelSpace : BorelSpace M := ⟨rfl⟩

def coordinateSource (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {region : Set SpatialPoint} (graph : H1amb region)
    (drift regularizer forcing lift : M → ℝ) : SpatialPoint → ℝ :=
  fun point => chart.volumeDensity data point *
    (drift (chart.chart.symm point) * RegularizedNorm.metricValue
      (coordinatePrincipal (chart.metricInCoordinates data) point)
      (coordinateGradientMap region graph point + gradient (lift ∘ chart.chart.symm) point)
      (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point))

theorem localWeakSol_of_variational_equation
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (hinside : ∀ point ∈ ball base radius, chart.chart.symm point ∈ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball base radius))
    (hgraph : ∀ value, localGraph value ∈ W12 (ball base radius))
    (hvalue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test)) :
    LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0)
      (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
      (localGraph function 0) (fun direction => localGraph function direction.succ) ∧
    MemLp (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
      2 (volume.restrict (ball base radius)) := by
  let region := ball base radius
  let compact := closedBall base radius
  let measure := volume.restrict region
  let density := chart.volumeDensity data
  let matrix := weightedInverseMetric (chart.metricInCoordinates data)
  let source := IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hclosed : IsCompact compact := isCompact_closedBall base radius
  have hdensityContinuous : ContinuousOn density compact :=
    (chart.volumeDensity_continuousOn data).mono htarget
  have hmatrixContinuous : ContinuousOn matrix compact := by
    intro point hpoint
    exact (weightedInverseMetric_contDiffAt
      (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
      (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos).continuousAt.continuousWithinAt
  obtain ⟨localSource, _hsourceContinuous, hsourceIdentity, hsourceFormula⟩ :=
    IntrinsicH1.exists_local_regularized_source_identity data hcompact chart base radius hradius
      htarget (fun point hpoint => subset_closure (hinside point hpoint))
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination
      localGraph hgraph hvalue drift regularizer forcing lift
      hdrift hregularizer hforcing hlift
  have hformula : (localSource function : SpatialPoint → ℝ) =ᵐ[measure] fun point =>
      drift (chart.chart.symm point) * RegularizedNorm.metricValue
        (coordinatePrincipal (chart.metricInCoordinates data) point)
        (coordinateGradientMap region (localGraph function) point +
          gradient (lift ∘ chart.chart.symm) point)
        (regularizer (chart.chart.symm point)) + forcing (chart.chart.symm point) :=
    hsourceFormula function
  have hpullback := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound
    hmeasureBound hdomination source
  have hsourcePointwise : (fun point => source (chart.chart.symm point))
      =ᵐ[measure] (localSource function : SpatialPoint → ℝ) := by
    filter_upwards [hpullback, ae_restrict_mem hregion] with point hpull hpoint
    change ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift function) point = source (inverse point) at hpull
    rw [hsourceIdentity function] at hpull
    rw [hinverseEq hpoint] at hpull
    exact hpull.symm
  have hdensityTop : MemLp density ⊤ measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
      hdensityContinuous ⊤
  have hsourceLp : MemLp (coordinateSource chart data (localGraph function)
      drift regularizer forcing lift) 2 measure := by
    have hproduct : MemLp (fun point => density point * localSource function point) 2 measure :=
      hdensityTop.mul (Lp.memLp (localSource function))
    apply hproduct.ae_eq
    filter_upwards [hformula] with point hpoint
    change density point * localSource function point = density point * _
    rw [hpoint]
  refine ⟨?_, hsourceLp⟩
  intro test htest hsupport htestRegion
  have htestSmooth : ContDiff ℝ ∞ test := htest
  have htestDomain : chart.chart.symm '' tsupport test ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact hinside point (htestRegion hpoint)
  let testGenerator : EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htestSmooth hsupport
      (htestRegion.trans (ball_subset_closedBall.trans htarget)) htestDomain
  have hvariational := hequation (testGenerator : IntrinsicH1 data domain hcompact)
  have hform := IntrinsicH1.dirichletForm_coordinateTest data hcompact chart hinterior
    base radius htarget inverse hinverse hinverseEq measureBound hmeasureBound hdomination
    localGraph hgraph hvalue test htestSmooth hsupport htestRegion htestDomain function
  have hsourceTest := chart.source_inner_coordinateTest data hcompact hinterior
    base radius htarget source test htestSmooth hsupport htestRegion htestDomain
  have hvariationalIntegral :
      (∫ point in region, density point *
        inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
          (coordinateGradientMap region (localGraph function) point)) (gradient test point)) =
        ∫ point in region, density point * source (chart.chart.symm point) * test point :=
    hform.symm.trans (hvariational.trans hsourceTest)
  have hsourceIntegral : (∫ point in region, density point * source (chart.chart.symm point) * test point) =
      ∫ point in region, coordinateSource chart data (localGraph function)
        drift regularizer forcing lift point * test point := by
    apply integral_congr_ae
    filter_upwards [hsourcePointwise, hformula] with point hsourceAt hformulaAt
    change density point * source (chart.chart.symm point) * test point =
      density point * _ * test point
    rw [hsourceAt, hformulaAt]
  have hterm (row column : SpatialIndex) : IntegrableOn
      (fun point => matrix point row column * localGraph function row.succ point * partialD column test point)
      region volume := by
    have hentry : ContinuousOn (fun point => matrix point row column) compact :=
      (tensorEntryMap row column).continuous.comp_continuousOn hmatrixContinuous
    have hpartial : Continuous (partialD column test) :=
      htest.continuous_partialD (by simp) column
    have hmultiplier : MemLp (fun point => matrix point row column * partialD column test point)
        2 measure :=
      WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed ball_subset_closedBall
        (hentry.mul hpartial.continuousOn) 2
    have hproduct := (Lp.memLp (localGraph function row.succ)).integrable_mul hmultiplier
    apply hproduct.congr
    exact Eventually.of_forall fun point => by
      change localGraph function row.succ point *
        (matrix point row column * partialD column test point) =
          matrix point row column * localGraph function row.succ point * partialD column test point
      ring
  have hprincipalPointwise : (fun point => density point *
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (coordinateGradientMap region (localGraph function) point)) (gradient test point))
      =ᵐ[measure] fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        matrix point row column * localGraph function row.succ point * partialD column test point := by
    filter_upwards [coordinateGradientMap_ae region (localGraph function), ae_restrict_mem hregion]
      with point hvector hpoint
    have hvectorEntry (row : SpatialIndex) :
        coordinateGradientMap region (localGraph function) point row = localGraph function row.succ point := by
      exact congrArg (fun vector : SpatialPoint => vector row) hvector
    have hsymmetry (row column : SpatialIndex) :
        (chart.metricInCoordinates data point)⁻¹ column row =
          (chart.metricInCoordinates data point)⁻¹ row column := by
      simpa only [star_trivial] using
        (Matrix.posDef_inv_iff.mpr (chart.metricInCoordinates_posDef data
          (htarget (ball_subset_closedBall hpoint)))).isHermitian.apply row column
    simp only [PiLp.inner_apply, Real.inner_apply, coordinatePrincipal,
      Elliptic.matrixCLM_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    change density point * ((chart.metricInCoordinates data point)⁻¹ column row *
      coordinateGradientMap region (localGraph function) point row * gradient test point column) =
        density point * (chart.metricInCoordinates data point)⁻¹ row column *
          localGraph function row.succ point * partialD column test point
    rw [hsymmetry, hvectorEntry, gradient_coordinate_apply]
    simp only [partialD, partialDerivative, spatialDirection]
    ring
  have hprincipalIntegral : (∫ point in region, density point *
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (coordinateGradientMap region (localGraph function) point)) (gradient test point)) =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex, ∫ point in region,
        matrix point row column * localGraph function row.succ point * partialD column test point := by
    calc
      _ = ∫ point in region, ∑ row : SpatialIndex, ∑ column : SpatialIndex,
          matrix point row column * localGraph function row.succ point * partialD column test point :=
        integral_congr_ae hprincipalPointwise
      _ = _ := by
        rw [integral_finsetSum _ (fun row _ => integrable_finsetSum _ (fun column _ => hterm row column))]
        apply Finset.sum_congr rfl
        intro row _
        exact integral_finsetSum _ (fun column _ => hterm row column)
  have hequality : (∑ row : SpatialIndex, ∑ column : SpatialIndex, ∫ point in region,
      matrix point row column * localGraph function row.succ point * partialD column test point) =
        ∫ point in region, coordinateSource chart data (localGraph function)
          drift regularizer forcing lift point * test point :=
    hprincipalIntegral.symm.trans (hvariationalIntegral.trans hsourceIntegral)
  simpa only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] using hequality

private def restrictCoordinateGraph (larger smaller : Set SpatialPoint)
    (hlarger : MeasurableSet larger) : H1amb larger →L[ℝ] H1amb smaller :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => L2D smaller)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun index =>
      (restrictL2 (Ω := smaller)).comp
        ((extendL2 hlarger).toContinuousLinearMap.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D larger) index)))

private theorem restrictCoordinateGraph_ae
    {larger smaller : Set SpatialPoint} (hlarger : MeasurableSet larger)
    (hsmaller : MeasurableSet smaller) (hsubset : smaller ⊆ larger)
    (value : H1amb larger) (index : Fin 4) :
    (restrictCoordinateGraph larger smaller hlarger value index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict smaller] (value index : SpatialPoint → ℝ) := by
  change (restrictL2 (Ω := smaller) (extendL2 hlarger (value index)) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict smaller] (value index : SpatialPoint → ℝ)
  exact coeFn_restrictL2_extendL2_of_subset hlarger hsmaller hsubset (value index)

private theorem restrictCoordinateGraph_mem_W12
    {larger smaller : Set SpatialPoint} (hlarger : MeasurableSet larger)
    (hsmaller : MeasurableSet smaller) (hsubset : smaller ⊆ larger)
    (value : H1amb larger) (hvalue : value ∈ W12 larger) :
    restrictCoordinateGraph larger smaller hlarger value ∈ W12 smaller := by
  let restricted := restrictCoordinateGraph larger smaller hlarger value
  have hweak : HasWeakGradOn smaller (restricted 0)
      (fun direction => restricted direction.succ) :=
    (EllipticPdes.Embedding.HasWeakGradOn.mono hsubset
      (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hvalue)).congr_ae
      (restrictCoordinateGraph_ae hlarger hsmaller hsubset value 0).symm
      (fun direction => (restrictCoordinateGraph_ae hlarger hsmaller hsubset value direction.succ).symm)
  have hnew := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn
    (Lp.memLp (restricted 0)) (fun direction => Lp.memLp (restricted direction.succ)) hweak
  have hequal : (WithLp.toLp 2 (Fin.cons ((Lp.memLp (restricted 0)).toLp (restricted 0))
      (fun direction => (Lp.memLp (restricted direction.succ)).toLp (restricted direction.succ))) :
        H1amb smaller) = restricted := by
    apply PiLp.ext
    intro index
    refine Fin.cases ?_ (fun direction => ?_) index
    · simpa only [PiLp.toLp_apply, Fin.cons_zero] using Lp.toLp_coeFn (restricted 0) (Lp.memLp _)
    · simpa only [PiLp.toLp_apply, Fin.cons_succ] using
        Lp.toLp_coeFn (restricted direction.succ) (Lp.memLp _)
  rw [hequal] at hnew
  exact hnew

theorem exists_interior_localWeakSol_of_variational_equation
    {domain : Set M} (data : SmoothInitialData M) (hopen : IsOpen domain)
    (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : center ∈ domain) (hinterior : (𝓡∂ 3).IsInteriorPoint center)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (function : IntrinsicH1 data domain hcompact)
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      IntrinsicH1.dirichletForm data hcompact function test =
        inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer forcing lift
          hdrift hregularizer hforcing hlift function) (IntrinsicH1.valueMap data hcompact test)) :
    let chart := interiorSmoothCoordinateChart center
    ∃ radius : ℝ, 0 < radius ∧ closedBall (chart.chart center) radius ⊆ chart.chart.target ∧
      (∀ point ∈ closedBall (chart.chart center) radius, chart.chart.symm point ∈ domain) ∧
      ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball (chart.chart center) radius),
        (∀ value, localGraph value ∈ W12 (ball (chart.chart center) radius)) ∧
        (∀ value, (localGraph value 0 : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball (chart.chart center) radius)]
            (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm) ∧
        LocalWeakSol (ball (chart.chart center) radius)
          (weightedInverseMetric (chart.metricInCoordinates data))
          (fun _ _ => 0) (fun _ => 0)
          (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
          (localGraph function 0) (fun direction => localGraph function direction.succ) ∧
        MemLp (coordinateSource chart data (localGraph function) drift regularizer forcing lift)
          2 (volume.restrict (ball (chart.chart center) radius)) := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  obtain ⟨outerRadius, houterPositive, houterTarget, inverse, hinverse, hinverseEq,
    measureBound, hmeasureBound, hdomination, outerGraph, houterGraph,
    _houterValueClass, houterValue, _houterWeak, _constant, _hconstant, _hbound⟩ :=
      IntrinsicH1.exists_interior_local_coordinate_map data hcompact center hinterior
  have hsourceCenter : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hpreimage : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    (chart.chart.tendsto_symm hsourceCenter) (hopen.mem_nhds hcenter)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterPositive) hpreimage)
  have hclosedOuter : closedBall base radius ⊆ ball base outerRadius :=
    fun point hpoint => (hclosed hpoint).1
  have hsubset : ball base radius ⊆ ball base outerRadius :=
    ball_subset_closedBall.trans hclosedOuter
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    hclosedOuter.trans (ball_subset_closedBall.trans houterTarget)
  have hinside : ∀ point ∈ closedBall base radius, chart.chart.symm point ∈ domain :=
    fun point hpoint => (hclosed hpoint).2
  let localGraph := (restrictCoordinateGraph (ball base outerRadius) (ball base radius)
    isOpen_ball.measurableSet).comp outerGraph
  have hgraph : ∀ value, localGraph value ∈ W12 (ball base radius) :=
    fun value => restrictCoordinateGraph_mem_W12 isOpen_ball.measurableSet
      isOpen_ball.measurableSet hsubset (outerGraph value) (houterGraph value)
  have hvalue : ∀ value, (localGraph value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)]
        (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    have hsmall : (outerGraph value 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)]
          (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm :=
      ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value)
    exact (restrictCoordinateGraph_ae isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) 0).trans hsmall
  have hsmallDomination : Measure.map inverse (volume.restrict (ball base radius)) ≤
      measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination
  have hsmallInverse : EqOn inverse chart.chart.symm (ball base radius) :=
    fun point hpoint => hinverseEq point (hsubset hpoint)
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨hweak, hsourceLp⟩ := localWeakSol_of_variational_equation data hcompact chart
    hchartInterior base radius hradius htarget
    (fun point hpoint => hinside point (ball_subset_closedBall hpoint))
    inverse hinverse hsmallInverse measureBound hmeasureBound hsmallDomination
    localGraph hgraph hvalue drift regularizer forcing lift
    hdrift hregularizer hforcing hlift function hequation
  exact ⟨radius, hradius, htarget, hinside, localGraph, hgraph, hvalue, hweak, hsourceLp⟩

end JSPPenrose.ManifoldMixedGraph.IntrinsicLocalPDE
