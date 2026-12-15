module

public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.LocalL2FluxEquation
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
Restriction of a measurable divergence equation preserves its actual
graph, flux, source and ellipticity. Smooth tests in the smaller domain
are legitimate tests in the original domain.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem vector_flux_test_identity
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hweak : ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
    (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (htest : IsTestFn region test) :
    (∫ point in region, inner ℝ (flux point) (gradient test point)) = 0 := by
  have hgradient : vectorOfClasses (fun index => htest.testGraph index.succ)
      =ᵐ[volume.restrict region] gradient test := by
    filter_upwards [vectorOfClasses_ae (fun index => htest.testGraph index.succ),
      ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)] with point hvector hcomponents
    rw [hvector]
    ext index
    change htest.testGraph index.succ point = _
    rw [IsTestFn.testGraph_succ, hcomponents index]
    simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
      (EllipticPdes.inner_gradient_right test point (EuclideanSpace.single index 1)).symm
  have h := hweak ⟨htest.testGraph, testGraph_mem_H01 htest⟩
  rw [L2.inner_def] at h
  apply (integral_congr_ae ?_).trans h
  filter_upwards [hgradient] with point hpoint
  rw [hpoint]

set_option maxHeartbeats 1600000 in
theorem exists_restricted_elliptic_equation
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hdomain : MeasurableSet domain) (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict domain))
    (ellipticity coefficientBound : ℝ)
    (hcoercive : ∀ᵐ point ∂volume.restrict domain, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict domain, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict domain] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 domain,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb domain) index.succ)) = 0) :
    ∃ (restrictedGraph : H1amb region) (restrictedFlux restrictedForcing :
        Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)),
      restrictedGraph ∈ W12 region ∧
      (∀ index, (restrictedGraph index : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] graph index) ∧
      (restrictedForcing =ᵐ[volume.restrict region] forcing) ∧
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) ∧
      (∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound) ∧
      (restrictedFlux =ᵐ[volume.restrict region] fun point =>
        coefficient point (vectorOfClasses (fun index => restrictedGraph index.succ) point) - restrictedForcing point) ∧
      (∀ test : H01 region,
        inner ℝ restrictedFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) := by
  let restrictedGraph := localGraphRestriction hdomain region graph
  have hgraphMem := localGraphRestriction_mem_W12 hdomain hregion hsubset graph hgraph
  have hcomponents (index : Fin (dimension + 1)) :
      (restrictedGraph index : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] (graph index : EuclideanSpace ℝ (Fin dimension) → ℝ) :=
    localGraphRestriction_ae hdomain hregion hsubset graph index
  have hgradients : ∀ᵐ point ∂volume.restrict region, ∀ index : Fin dimension,
      restrictedGraph index.succ point = graph index.succ point :=
    ae_all_iff.mpr (fun index : Fin dimension => hcomponents index.succ)
  have hfluxMem := (Lp.memLp flux).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hforcingMem := (Lp.memLp forcing).mono_measure (Measure.restrict_mono hsubset le_rfl)
  let restrictedFlux := hfluxMem.toLp flux
  let restrictedForcing := hforcingMem.toLp forcing
  refine ⟨restrictedGraph, restrictedFlux, restrictedForcing, hgraphMem, hcomponents,
    hforcingMem.coeFn_toLp, ae_restrict_of_ae_restrict_of_subset hsubset hcoercive,
    ae_restrict_of_ae_restrict_of_subset hsubset hbound, ?_, ?_⟩
  · filter_upwards [hfluxMem.coeFn_toLp, hforcingMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsubset hflux,
      ae_restrict_of_ae_restrict_of_subset hsubset (vectorOfClasses_ae (fun index => graph index.succ)),
      vectorOfClasses_ae (fun index => restrictedGraph index.succ),
      hgradients]
      with point hnewFlux hnewForcing hformula horiginal hnew hgradient
    have hvector : vectorOfClasses (fun index => restrictedGraph index.succ) point =
        vectorOfClasses (fun index => graph index.succ) point := by
      rw [hnew, horiginal]
      ext index
      exact hgradient index
    rw [hnewFlux, hnewForcing, hvector, hformula]
  · apply vector_flux_equation_of_test_functions restrictedFlux
    intro test htest
    calc
      _ = ∫ point in region, inner ℝ (flux point) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hfluxMem.coeFn_toLp] with point hpoint
        rw [hpoint]
      _ = ∫ point in domain, inner ℝ (flux point) (gradient test point) := by
        have hzero (point : EuclideanSpace ℝ (Fin dimension)) (hpoint : point ∉ region) :
            inner ℝ (flux point) (gradient test point) = 0 := by
          have hderivative := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (htest.2.2 h))
          simp only [gradient, hderivative, map_zero, inner_zero_right]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint =>
            hzero point (fun h => hpoint (hsubset h)))]
      _ = 0 := vector_flux_test_identity flux hweak test (htest.mono hsubset)

theorem restricted_forcing_six_bound
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hsubset : region ⊆ domain)
    (forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict domain))
    (hforcing : MemLp forcing 6 (volume.restrict domain))
    (restricted : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hformula : restricted =ᵐ[volume.restrict region] forcing) :
    MemLp restricted 6 (volume.restrict region) ∧
      (eLpNorm restricted 6 (volume.restrict region)).toReal ≤
        (eLpNorm forcing 6 (volume.restrict domain)).toReal := by
  have hmeasure : volume.restrict region ≤ volume.restrict domain :=
    Measure.restrict_mono hsubset le_rfl
  have hmem := hforcing.mono_measure hmeasure
  refine ⟨hmem.ae_eq hformula.symm, ?_⟩
  rw [eLpNorm_congr_ae hformula]
  exact ENNReal.toReal_mono hforcing.eLpNorm_ne_top (eLpNorm_mono_measure forcing hmeasure)

end

end JSPPenrose.NonlinearEvans
