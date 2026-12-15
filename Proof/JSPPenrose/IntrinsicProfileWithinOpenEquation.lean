module

public import JSPPenrose.IntrinsicProfileWithinWeakCoordinates
public import JSPPenrose.LocalToGlobalVectorFlux
public import JSPPenrose.BoundedL2Multiplier
public import JSPPenrose.LocalW12Restriction

/-! The actual finite-C1 profile equation on an open coordinate region. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity CoupledWarp NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance withinOpenEquationMeasurableSpace : MeasurableSpace M := borel M
local instance withinOpenEquationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem profileWithin_weak_equation_on_open
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomain : closure domain ⊆ prescribedRegion) (hdomainInterior : domain ⊆ interior prescribedRegion)
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (region : Set SpatialPoint) (hopen : IsOpen region)
    (htarget : region ⊆ chart.chart.target) (hinside : chart.chart.symm '' region ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse) (hinverseEq : EqOn inverse chart.chart.symm region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hgraph : ∀ function, localGraph function ∈ W12 region)
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] (valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed prescribedRegion)
    (hcontinuous : Continuous prescribed) (viscosity capillarity : ℝ)
    (densityBound : ℝ) (hdensity : ∀ᵐ point ∂volume.restrict region,
      ‖chart.volumeDensity data point‖ ≤ densityBound)
    (function : IntrinsicH1 data domain hcompact)
    (hflux : MemLp (fun point => metricViscousProfileFlux scale hscale
      (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
      (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point
      (coordinateGradientMap region (localGraph function) point)) 2 (volume.restrict region))
    (hequation : ∀ test : IntrinsicH1 data domain hcompact,
      profileFluxFunctional data hcompact scale hscale prescribed hcontinuous function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
          inner ℝ (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain
            scale hscale prescribed hprescribed function) (valueMap data hcompact test)) :
    ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ (metricViscousProfileFlux scale hscale
        (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹))
        (chart.volumeDensity data) (prescribed ∘ chart.chart.symm) viscosity point
        (coordinateGradientMap region (localGraph function) point)) (gradient test point)) =
      ∫ point in region, chart.volumeDensity data point *
        (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale
          prescribed hprescribed function (chart.chart.symm point) - capillarity * localGraph function 0 point) * test point := by
  let source := profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain
    scale hscale prescribed hprescribed function
  let pulled := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination source
  let density := chart.volumeDensity data
  have hdensityMeasurable : AEStronglyMeasurable density (volume.restrict region) :=
    (chart.volumeDensity_continuousOn data |>.mono htarget).aestronglyMeasurable hopen.measurableSet
  let weighted (value : L2D region) :=
    BoundedL2Multiplier.scalar density hdensityMeasurable densityBound hdensity value
  let forcing := weighted (pulled - capillarity • localGraph function 0)
  have hforcing : forcing =ᵐ[volume.restrict region] fun point => density point *
      (source (chart.chart.symm point) - capillarity * localGraph function 0 point) := by
    filter_upwards [BoundedL2Multiplier.scalar_ae density hdensityMeasurable densityBound hdensity
      (pulled - capillarity • localGraph function 0),
      Lp.coeFn_sub pulled (capillarity • localGraph function 0),
      Lp.coeFn_smul capillarity (localGraph function 0),
      ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination source,
      ae_restrict_mem hopen.measurableSet] with point hproduct hsub hsmul hpull hpoint
    rw [hproduct, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hpull, hinverseEq hpoint]
  let actualFlux := fun point => metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹)) density
    (prescribed ∘ chart.chart.symm) viscosity point (coordinateGradientMap region (localGraph function) point)
  let flux := hflux.toLp actualFlux
  have hfluxAE : flux =ᵐ[volume.restrict region] actualFlux := hflux.coeFn_toLp
  have hlocal : ∀ point ∈ region, ∃ radius > (0 : ℝ), ball point radius ⊆ region ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball point radius) test →
        (∫ location in region, inner ℝ (flux location) (gradient test location)) =
          ∫ location in region, forcing location * test location := by
    intro center hcenter
    obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hcenter)
    have hsmall : ball center radius ⊆ region := ball_subset_closedBall.trans hclosed
    let graphMap := (localGraphRestriction hopen.measurableSet (ball center radius)).comp localGraph
    have hsmallGraph (value : IntrinsicH1 data domain hcompact) : graphMap value ∈ W12 (ball center radius) :=
      localGraphRestriction_mem_W12 hopen.measurableSet isOpen_ball.measurableSet hsmall _ (hgraph value)
    have hcomponent (value : IntrinsicH1 data domain hcompact) (index : Fin 4) :
        (graphMap value index : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] localGraph value index :=
      localGraphRestriction_ae hopen.measurableSet isOpen_ball.measurableSet hsmall _ index
    have hsmallValue (value : IntrinsicH1 data domain hcompact) :
        (graphMap value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)]
          (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm :=
      (hcomponent value 0).trans (ae_restrict_of_ae_restrict_of_subset hsmall (hvalue value))
    have hvector : coordinateGradientMap (ball center radius) (graphMap function)
        =ᵐ[volume.restrict (ball center radius)] coordinateGradientMap region (localGraph function) := by
      filter_upwards [coordinateGradientMap_ae _ _,
        ae_restrict_of_ae_restrict_of_subset hsmall (coordinateGradientMap_ae _ _),
        ae_all_iff.mpr (fun direction : SpatialIndex => hcomponent function direction.succ)]
          with point hfirst hsecond hentries
      rw [hfirst, hsecond]
      apply WithLp.ofLp_injective
      funext direction
      exact hentries direction
    have hsmallInverse : EqOn inverse chart.chart.symm (ball center radius) := hinverseEq.mono hsmall
    have hsmallMeasure := (Measure.map_mono (Measure.restrict_mono_set volume hsmall) hinverse).trans hdomination
    have hsmallEquation := profileWithin_weak_coordinate_equation data hcompact prescribedRegion
      hprescribedRegion hdomain hdomainInterior chart hinterior center radius (hclosed.trans htarget)
      ((image_mono hsmall).trans hinside) inverse hinverse hsmallInverse measureBound hmeasureBound
      hsmallMeasure graphMap hsmallGraph hsmallValue scale hscale prescribed hprescribed hcontinuous
      viscosity capillarity function hequation
    refine ⟨radius, hradius, hsmall, ?_⟩
    intro test htest
    have hleft : (∫ point in region, inner ℝ (flux point) (gradient test point)) =
        ∫ point in ball center radius, inner ℝ (flux point) (gradient test point) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen.measurableSet hsmall
      intro point hpoint
      have hzero := fderiv_of_notMem_tsupport ℝ (fun hp => hpoint.2 (htest.tsupport_subset hp))
      simp only [gradient, hzero, map_zero, inner_zero_right]
    have hright : (∫ point in region, forcing point * test point) =
        ∫ point in ball center radius, forcing point * test point := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen.measurableSet hsmall
      intro point hpoint
      rw [image_eq_zero_of_notMem_tsupport (fun hp => hpoint.2 (htest.tsupport_subset hp)), mul_zero]
    rw [hleft, hright]
    have hsmallFlux : (∫ point in ball center radius, inner ℝ (flux point) (gradient test point)) =
        ∫ point in ball center radius, inner ℝ (metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹)) density
          (prescribed ∘ chart.chart.symm) viscosity point
          (coordinateGradientMap (ball center radius) (graphMap function) point)) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmall hfluxAE, hvector] with point hfluxPoint hvectorPoint
      rw [hfluxPoint]
      simp only [actualFlux, hvectorPoint]
    have hsmallForcing : (∫ point in ball center radius, forcing point * test point) =
        ∫ point in ball center radius, density point *
          (source (chart.chart.symm point) - capillarity * graphMap function 0 point) * test point := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmall hforcing, hcomponent function 0]
        with point hforcingPoint hvaluePoint
      rw [hforcingPoint, hvaluePoint]
    rw [hsmallFlux, hsmallForcing]
    have hsourceAE := chart.profileSourceWithin_coordinate_ae_on_open data hcompact
      prescribedRegion hprescribedRegion hdomain hdomainInterior scale hscale prescribed hprescribed
      (ball center radius) isOpen_ball (hsmall.trans htarget) ((image_mono hsmall).trans hinside)
      inverse hinverse hsmallInverse measureBound hmeasureBound hsmallMeasure graphMap hsmallGraph hsmallValue function
    have hsourcePair : Integrable (fun point => density point * source (chart.chart.symm point) * test point)
        (volume.restrict (ball center radius)) := by
      have htestWhole : IsTestFn region test := htest.mono hsmall
      have hproduct := integrable_mul_testFn (weighted pulled) htestWhole.contDiff htestWhole.hasCompactSupport
      have hagree : weighted pulled =ᵐ[volume.restrict region] fun point => density point * source (chart.chart.symm point) := by
        filter_upwards [BoundedL2Multiplier.scalar_ae density hdensityMeasurable densityBound hdensity pulled,
          ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination source,
          ae_restrict_mem hopen.measurableSet] with point hweight hpull hp
        rw [hweight, hpull, hinverseEq hp]
      exact (hproduct.mono_measure (Measure.restrict_mono hsmall le_rfl)).congr
        ((ae_restrict_of_ae_restrict_of_subset hsmall hagree).mono fun point hp => congrArg (fun value => value * test point) hp)
    have hvaluePair : Integrable (fun point => density point * graphMap function 0 point * test point)
        (volume.restrict (ball center radius)) := by
      have hproduct := integrable_mul_testFn (weighted (localGraph function 0)) htest.contDiff htest.hasCompactSupport
      apply (hproduct.mono_measure (Measure.restrict_mono hsmall le_rfl)).congr
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmall
        (BoundedL2Multiplier.scalar_ae density hdensityMeasurable densityBound hdensity (localGraph function 0)),
        hcomponent function 0] with point hweighted hvaluePoint
      rw [hweighted, hvaluePoint]
    have hequalSource : (∫ point in ball center radius, metricProfileSource scale hscale
        (fun other => positiveMatrixFrame ((chart.metricInCoordinates data other)⁻¹)) density
        (prescribed ∘ chart.chart.symm)
        (fun other => CoordinateInitialData.matrixForm (chart.tensorInCoordinates data other))
        (gradient (prescribed ∘ chart.chart.symm)) point
        (coordinateGradientMap (ball center radius) (graphMap function) point) * test point) =
        ∫ point in ball center radius, density point * source (chart.chart.symm point) * test point := by
      apply integral_congr_ae
      filter_upwards [hsourceAE] with point hp
      rw [chart.metricProfileSource_eq_density_profileCoordinateSource, ← hp]
    have heq := hsmallEquation test htest
    rw [hequalSource] at heq
    rw [show (fun point => density point * (source (chart.chart.symm point) - capillarity * graphMap function 0 point) * test point) =
        (fun point => density point * source (chart.chart.symm point) * test point -
          capillarity * (density point * graphMap function 0 point * test point)) by funext point; ring,
      integral_sub hsourcePair (hvaluePair.const_mul capillarity), integral_const_mul]
    linarith only [heq]
  intro test htest
  have h := vector_flux_identity_of_local_ball_tests region flux forcing hlocal test htest
  have hleft := integral_congr_ae ((hfluxAE).mono fun point hp => congrArg (fun value => inner ℝ value (gradient test point)) hp)
  have hright := integral_congr_ae (hforcing.mono fun point hp => congrArg (fun value => value * test point) hp)
  exact hleft.symm.trans (h.trans hright)

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
