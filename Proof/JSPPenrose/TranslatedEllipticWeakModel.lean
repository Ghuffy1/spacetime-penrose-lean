module

public import JSPPenrose.MeasurableFluxSecant
public import JSPPenrose.InteriorDifferenceGraph
public import JSPPenrose.ShiftedDivergenceEquation
public import JSPPenrose.LocalL2FluxEquation

/-!
The actual interior difference graph satisfies a measurable uniformly
elliptic divergence equation. Its L6 forcing is derived from the spatial
flux error and the bounded scalar-source segment average.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

set_option maxHeartbeats 4000000 in
theorem interiorDifferenceGraph_gradient_ae
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hdomain : MeasurableSet domain) (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (direction : Fin dimension) (step : ℝ)
    (hshiftInside : ∀ point ∈ region, point + hshift direction step ∈ domain)
    (graph : H1amb domain) :
    vectorOfClasses (fun index : Fin dimension =>
      (interiorDifferenceGraph hdomain hregion direction step graph) index.succ) =ᵐ[volume.restrict region]
      fun point => step⁻¹ •
        (vectorOfClasses (fun index : Fin dimension => graph index.succ) (point + hshift direction step) -
          vectorOfClasses (fun index : Fin dimension => graph index.succ) point) := by
  have hglobal : ∀ᵐ point ∂volume, point ∈ domain →
      vectorOfClasses (fun index : Fin dimension => graph index.succ) point =
        WithLp.toLp 2 (fun index : Fin dimension => graph index.succ point) :=
    (ae_restrict_iff' hdomain).mp (vectorOfClasses_ae (fun index : Fin dimension => graph index.succ))
  filter_upwards [vectorOfClasses_ae (fun index : Fin dimension =>
      (interiorDifferenceGraph hdomain hregion direction step graph) index.succ),
    ae_all_iff.mpr (fun index : Fin dimension => interiorDifferenceComponent_ae hdomain hregion hsubset
      direction step hshiftInside (graph index.succ)),
    ae_restrict_of_ae hglobal,
    ae_restrict_of_ae (ae_comp_add_right (hshift direction step) hglobal), ae_restrict_mem hregion]
    with point hvector hcomponent horiginal hshifted hpoint
  rw [hvector, horiginal (hsubset hpoint), hshifted (hshiftInside point hpoint)]
  ext index
  change interiorDifferenceComponent hdomain hregion direction step (graph index.succ) point = _
  rw [hcomponent index]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul]

theorem translated_elliptic_weak_model
    {domain region : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain) (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (hsubset : region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    (flux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hfluxMeasurable : Measurable (Function.uncurry flux))
    (originalFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict domain))
    (horiginalFlux : originalFlux =ᵐ[volume.restrict domain] fun point =>
      flux point (vectorOfClasses (fun index => graph index.succ) point))
    (source : EuclideanSpace ℝ (Fin 3) → ℝ) (hsource : Measurable source)
    (sourceBound : ℝ) (hsourceBound : ∀ point, |source point| ≤ sourceBound)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin 3) → ℝ, IsTestFn domain test →
      (∫ point in domain, inner ℝ (originalFlux point) (gradient test point)) =
        ∫ point in domain, source point * test point)
    (direction : Fin 3) (step : ℝ) (hstep : step ≠ 0)
    (hshiftInside : ∀ point ∈ region, point + hshift direction step ∈ domain)
    (ellipticity bound spatialBound : ℝ) (hellipticity : 0 < ellipticity)
    (hbound : 0 ≤ bound) (hellipticityBound : ellipticity ≤ bound)
    (hmonotone : ∀ point ∈ region, ∀ first second,
      ellipticity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux (point + hshift direction step) first -
          flux (point + hshift direction step) second) (first - second))
    (hlipschitz : ∀ point ∈ region, ∀ first second,
      ‖flux (point + hshift direction step) first - flux (point + hshift direction step) second‖ ≤
        bound * ‖first - second‖)
    (hspatial : ∀ point ∈ region,
      ‖flux (point + hshift direction step) (vectorOfClasses (fun index => graph index.succ) point) -
        flux point (vectorOfClasses (fun index => graph index.succ) point)‖ ≤
          spatialBound * |step| * ‖vectorOfClasses (fun index => graph index.succ) point‖)
    (hgradientSix : MemLp (vectorOfClasses (fun index => graph index.succ)) 6 (volume.restrict region)) :
    let difference := interiorDifferenceGraph hdomain.measurableSet hregion.measurableSet direction step graph
    let coefficient := translatedSecantMatrix ellipticity flux
      (vectorOfClasses (fun index => graph index.succ)) (hshift direction step)
    difference ∈ W12 region ∧ Measurable coefficient ∧
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) ∧
      (∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ 3 * bound) ∧
      ∃ forcing resultingFlux : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region),
        MemLp forcing 6 (volume.restrict region) ∧
        (forcing =ᵐ[volume.restrict region] fun point =>
          -translatedSpatialError flux (vectorOfClasses (fun index => graph index.succ))
            (hshift direction step) step point -
            segmentSourceAverage (domain.indicator source) direction step point • EuclideanSpace.single direction (1:ℝ)) ∧
        (resultingFlux =ᵐ[volume.restrict region] fun point =>
          coefficient point (vectorOfClasses (fun index => difference index.succ) point) - forcing point) ∧
        (∀ test : H01 region,
          inner ℝ resultingFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) := by
  classical
  dsimp only
  let rawGradient := vectorOfClasses (fun index => graph index.succ)
  let displacement := hshift direction step
  let difference := interiorDifferenceGraph hdomain.measurableSet hregion.measurableSet direction step graph
  let coefficient := translatedSecantMatrix ellipticity flux rawGradient displacement
  have hrawMeasurable : Measurable (rawGradient : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    (Lp.stronglyMeasurable rawGradient).measurable
  have hcoefficient : Measurable coefficient := measurable_translatedSecantMatrix
    ellipticity hfluxMeasurable hrawMeasurable displacement
  have hbounds : ∀ point ∈ region,
      (∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) ∧
        ‖coefficient point‖ ≤ 3 * bound := by
    intro point hpoint
    exact translatedSecantMatrix_bounds ellipticity bound hellipticity.le hbound hellipticityBound
      flux rawGradient displacement point (hmonotone point hpoint) (hlipschitz point hpoint)
  have herrorSix : MemLp (translatedSpatialError flux rawGradient displacement step) 6
      (volume.restrict region) := by
    apply translatedSpatialError_memLp hfluxMeasurable hrawMeasurable hgradientSix displacement
      step hstep spatialBound
    exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint => hspatial point hpoint
  have hextendedSource : Measurable (domain.indicator source) := hsource.indicator hdomain.measurableSet
  have hextendedSourceBound (point : EuclideanSpace ℝ (Fin 3)) :
      |domain.indicator source point| ≤ sourceBound := by
    by_cases hpoint : point ∈ domain
    · rw [Set.indicator_of_mem hpoint]
      exact hsourceBound point
    · rw [Set.indicator_of_notMem hpoint, abs_zero]
      exact (abs_nonneg (source point)).trans (hsourceBound point)
  have haverageSix : MemLp (fun point => segmentSourceAverage (domain.indicator source) direction step point •
      EuclideanSpace.single direction (1:ℝ)) 6 (volume.restrict region) :=
    (segmentSourceAverage_memLp hextendedSource hextendedSourceBound direction step region 6).continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single direction (1:ℝ)))
  let forcingFunction := fun point => -translatedSpatialError flux rawGradient displacement step point -
    segmentSourceAverage (domain.indicator source) direction step point • EuclideanSpace.single direction (1:ℝ)
  have hforcingSix : MemLp forcingFunction 6 (volume.restrict region) := herrorSix.neg.sub haverageSix
  have hforcingTwo : MemLp forcingFunction 2 (volume.restrict region) := hforcingSix.mono_exponent (by norm_num)
  let forcing := hforcingTwo.toLp forcingFunction
  have hforcingAE : (forcing : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume.restrict region] forcingFunction := hforcingTwo.coeFn_toLp
  let differenceGradient := vectorOfClasses (fun index => difference index.succ)
  have hproductTwo : MemLp (fun point => coefficient point (differenceGradient point)) 2
      (volume.restrict region) := by
    apply (Lp.memLp differenceGradient).of_le_mul
      ((show Continuous (fun p : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint => p.1 p.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hcoefficient.aestronglyMeasurable.prodMk (Lp.memLp differenceGradient).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem hregion.measurableSet] with point hpoint
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hbounds point hpoint).2 (norm_nonneg _))
  let fluxFunction := fun point => coefficient point (differenceGradient point) - forcing point
  have hresultTwo : MemLp fluxFunction 2 (volume.restrict region) := hproductTwo.sub (Lp.memLp forcing)
  let resultingFlux := hresultTwo.toLp fluxFunction
  have hresultAE : (resultingFlux : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume.restrict region] fluxFunction := hresultTwo.coeFn_toLp
  let extended : Lp (EuclideanSpace ℝ (Fin 3)) 2 volume :=
    ((memLp_indicator_iff_restrict hdomain.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp originalFlux)).toLp (domain.indicator originalFlux)
  have hextended : extended =ᵐ[volume] domain.indicator originalFlux := MemLp.coeFn_toLp _
  have hglobalFlux : ∀ᵐ point ∂volume, point ∈ domain →
      extended point = flux point (rawGradient point) := by
    filter_upwards [hextended, (ae_restrict_iff' hdomain.measurableSet).mp horiginalFlux]
      with point hextended horiginal hpoint
    rw [hextended, Set.indicator_of_mem hpoint, horiginal hpoint]
  have hfluxIdentity : resultingFlux =ᵐ[volume.restrict region] fun point =>
      step⁻¹ • (extended (point + displacement) - extended point) +
        segmentSourceAverage (domain.indicator source) direction step point • EuclideanSpace.single direction (1:ℝ) := by
    filter_upwards [hresultAE, hforcingAE,
      interiorDifferenceGraph_gradient_ae hdomain.measurableSet hregion.measurableSet hsubset
        direction step hshiftInside graph,
      ae_restrict_of_ae hglobalFlux,
      ae_restrict_of_ae (ae_comp_add_right displacement hglobalFlux), ae_restrict_mem hregion.measurableSet]
      with point hresult hforcing hdifference horiginal hshifted hpoint
    rw [hresult]
    change coefficient point (differenceGradient point) - forcing point = _
    rw [hforcing]
    rw [horiginal (hsubset hpoint), hshifted (hshiftInside point hpoint)]
    change coefficient point (differenceGradient point) - forcingFunction point = _
    have hidentity := translated_flux_secant_identity ellipticity flux rawGradient displacement step point
    change step⁻¹ • (flux (point + displacement) (rawGradient (point + displacement)) -
      flux point (rawGradient point)) = coefficient point
        (step⁻¹ • (rawGradient (point + displacement) - rawGradient point)) +
          translatedSpatialError flux rawGradient displacement step point at hidentity
    change differenceGradient point = _ at hdifference
    rw [hdifference, hidentity]
    dsimp only [forcingFunction]
    abel
  have hextendedWeak := extend_vector_flux_equation hdomain.measurableSet originalFlux source hweak
  refine ⟨interiorDifferenceGraph_mem_W12 hdomain hregion hsubset direction step hshiftInside graph hgraph,
    hcoefficient, (ae_restrict_mem hregion.measurableSet).mono (fun point hpoint => (hbounds point hpoint).1),
    (ae_restrict_mem hregion.measurableSet).mono (fun point hpoint => (hbounds point hpoint).2),
    forcing, resultingFlux, hforcingSix.ae_eq hforcingAE.symm, hforcingAE, hresultAE, ?_⟩
  apply vector_flux_equation_of_whole_tests hregion.measurableSet resultingFlux _ hfluxIdentity
  intro test htest
  exact shifted_divergence_equation hsubset extended (domain.indicator source) hextendedSource
    sourceBound hextendedSourceBound direction step hstep hshiftInside hextendedWeak htest

end

end JSPPenrose.NonlinearEvans
