module

public import JSPPenrose.MetricProfileH2
public import JSPPenrose.MetricProfileDirichletExistence
public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.ArtificialDirichletWeakReflection
public import EllipticPdes.Sobolev.GraphEuclidean
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Restriction of the actual zero-boundary profile equation to interior coordinate balls. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans
open JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

theorem completed_profile_equation_of_tests
    (center : SpatialPoint) (radius : ℝ)
    (flux : SpatialPoint → SpatialPoint → SpatialPoint)
    (hflux : Continuous (Function.uncurry flux))
    (hzero : ∀ point, flux point 0 = 0)
    (bound : ℝ)
    (hbound : ∀ point ∈ ball center radius, ∀ first second,
      ‖flux point first - flux point second‖ ≤ bound * ‖first - second‖)
    (graph : H1amb (ball center radius)) (forcing : L2D (ball center radius))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ point in ball center radius, inner ℝ
        (flux point (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
      ∫ point in ball center radius, forcing point * test point) :
    ∀ test : H01 (ball center radius),
      (∫ point in ball center radius, inner ℝ
        (flux point (vectorOfClasses (fun index => graph index.succ) point))
        (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ) point)) =
      inner ℝ forcing ((test : H1amb (ball center radius)) 0) := by
  let region := ball center radius
  let raw := vectorOfClasses (fun index => graph index.succ)
  have hmeasurable : AEStronglyMeasurable (fun point => flux point (raw point))
      (volume.restrict region) :=
    hflux.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable raw))
  have hLp : MemLp (fun point => flux point (raw point)) 2 (volume.restrict region) := by
    apply (Lp.memLp raw).of_le_mul (c := bound) hmeasurable
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
    simpa only [hzero, sub_zero] using hbound point hpoint (raw point) 0
  let components := fun index => (hLp.eval_piLp index).toLp (fun point => flux point (raw point) index)
  have hcomponents (index : SpatialIndex) : components index =ᵐ[volume.restrict region]
      fun point => flux point (raw point) index := (hLp.eval_piLp index).coeFn_toLp
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, forcing point * test point := by
    have hterm (index : SpatialIndex) : IntegrableOn
        (fun point => components index point * partialD index test point) region volume :=
      (Lp.memLp (components index)).integrable_mul (htest.memLp_partialD index)
    calc
      _ = ∫ point in region, ∑ index : SpatialIndex, components index point * partialD index test point :=
        (integral_finsetSum _ (fun index _ => hterm index)).symm
      _ = ∫ point in region, inner ℝ (flux point (raw point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply,
          partialD, partialDerivative, spatialDirection]
      _ = _ := hequation test htest
  intro test
  have h := flux_identity_on_H01_of_tests components forcing htests test.property
  rw [← vectorOfClasses_inner, L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [vectorOfClasses_ae components, ae_all_iff.mpr hcomponents] with point hvector hentries
  rw [hvector]
  congr 1
  ext index
  exact (hentries index).symm

theorem profile_equation_localizes
    (domain : Set SpatialPoint) (hdomain : MeasurableSet domain)
    (center : SpatialPoint) (radius : ℝ) (hinside : ball center radius ⊆ domain)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (viscosity capillarity : ℝ) (source : SpatialPoint → SpatialPoint → ℝ)
    (function : EllipticPdes.H1Graph.H01 volume domain)
    (hequation : ∀ test : EllipticPdes.H1Graph.H01 volume domain,
      (∫ point in domain, inner ℝ
        (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
          (EllipticPdes.H1Graph.gradL function.val point))
        (EllipticPdes.H1Graph.gradL test.val point)) +
      capillarity * (∫ point in domain, density point *
        EllipticPdes.H1Graph.fnL function.val point * EllipticPdes.H1Graph.fnL test.val point) =
      ∫ point in domain, source point (EllipticPdes.H1Graph.gradL function.val point) *
        EllipticPdes.H1Graph.fnL test.val point) :
    let graph := localGraphRestriction hdomain (ball center radius)
      (EllipticPdes.H1Graph.h1Equiv domain function.val)
    graph ∈ W12 (ball center radius) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
        (∫ point in ball center radius, inner ℝ
          (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
            (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) +
        capillarity * (∫ point in ball center radius, density point * graph 0 point * test point) =
        ∫ point in ball center radius,
          source point (vectorOfClasses (fun index => graph index.succ) point) * test point := by
  let whole := EllipticPdes.H1Graph.h1Equiv domain function.val
  let graph := localGraphRestriction hdomain (ball center radius) whole
  have hwhole : whole ∈ W12 domain :=
    (EllipticPdes.H1Graph.h1Equiv_mem_W12_iff function.val).mpr
      (EllipticPdes.H1Graph.H01_le_W12 function.property)
  have hgraph := localGraphRestriction_mem_W12 hdomain isOpen_ball.measurableSet hinside whole hwhole
  have hcomponents := localGraphRestriction_ae hdomain isOpen_ball.measurableSet hinside whole
  have hvalue : graph 0 =ᵐ[volume.restrict (ball center radius)]
      EllipticPdes.H1Graph.fnL function.val := hcomponents 0
  have hwholeGradient : vectorOfClasses (fun index => whole index.succ) =
      EllipticPdes.H1Graph.gradL function.val := by
    have h := congrArg EllipticPdes.H1Graph.gradL
      ((EllipticPdes.H1Graph.h1Equiv domain).symm_apply_apply function.val)
    simpa only [EllipticPdes.H1Graph.h1Equiv_symm_apply,
      EllipticPdes.H1Graph.gradL_mk, vectorOfClasses, whole] using h
  have hgradient : vectorOfClasses (fun index => graph index.succ) =ᵐ[volume.restrict (ball center radius)]
      EllipticPdes.H1Graph.gradL function.val := by
    filter_upwards [vectorOfClasses_ae (fun index => graph index.succ),
      ae_restrict_of_ae_restrict_of_subset hinside (vectorOfClasses_ae (fun index => whole index.succ)),
      ae_all_iff.mpr (fun index : SpatialIndex => hcomponents index.succ)]
      with point hlocal hglobal hentries
    rw [hlocal, ← hwholeGradient, hglobal]
    congr 1
    funext index
    exact hentries index
  refine ⟨hgraph, ?_⟩
  intro test htest
  let globalTest : EllipticPdes.H1Graph.H01 volume domain :=
    ⟨EllipticPdes.H1Graph.testGraphₗ volume domain ⟨test, htest.mono hinside⟩,
      EllipticPdes.H1Graph.testGraphₗ_mem_H01 _⟩
  have htestGradient := EllipticPdes.H1Graph.coeFn_gradL_testGraphₗ
    (μ := volume) (⟨test, htest.mono hinside⟩ : EllipticPdes.testFunctions domain)
  have htestValue := EllipticPdes.H1Graph.coeFn_fnL_testGraphₗ
    (μ := volume) (⟨test, htest.mono hinside⟩ : EllipticPdes.testFunctions domain)
  have htestZero (point : SpatialPoint) (hpoint : point ∉ ball center radius) : test point = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (htest.tsupport_subset hmem))
  have htestGradientZero (point : SpatialPoint) (hpoint : point ∉ ball center radius) :
      gradient test point = 0 := by
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ test point) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun hmem => hpoint (htest.tsupport_subset hmem)), map_zero]
  have hfluxIntegral : (∫ point in domain, inner ℝ
      (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
        (EllipticPdes.H1Graph.gradL function.val point)) (EllipticPdes.H1Graph.gradL globalTest.val point)) =
      ∫ point in ball center radius, inner ℝ
        (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
          (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
    calc
      _ = ∫ point in domain, inner ℝ
          (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
            (EllipticPdes.H1Graph.gradL function.val point)) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [htestGradient] with point hpoint
        rw [hpoint]
      _ = ∫ point in ball center radius, inner ℝ
          (metricViscousProfileFlux scale hscale frame density prescribed viscosity point
            (EllipticPdes.H1Graph.gradL function.val point)) (gradient test point) :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hdomain hinside
          (fun point hpoint => by rw [htestGradientZero point hpoint.2, inner_zero_right])
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        rw [hpoint]
  have hvalueIntegral : (∫ point in domain, density point *
      EllipticPdes.H1Graph.fnL function.val point * EllipticPdes.H1Graph.fnL globalTest.val point) =
      ∫ point in ball center radius, density point * graph 0 point * test point := by
    calc
      _ = ∫ point in domain, density point * EllipticPdes.H1Graph.fnL function.val point * test point := by
        apply integral_congr_ae
        filter_upwards [htestValue] with point hpoint
        rw [hpoint]
      _ = ∫ point in ball center radius, density point * EllipticPdes.H1Graph.fnL function.val point * test point :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hdomain hinside
          (fun point hpoint => by rw [htestZero point hpoint.2, mul_zero])
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hvalue] with point hpoint
        rw [hpoint]
  have hsourceIntegral : (∫ point in domain,
      source point (EllipticPdes.H1Graph.gradL function.val point) * EllipticPdes.H1Graph.fnL globalTest.val point) =
      ∫ point in ball center radius, source point
        (vectorOfClasses (fun index => graph index.succ) point) * test point := by
    calc
      _ = ∫ point in domain, source point (EllipticPdes.H1Graph.gradL function.val point) * test point := by
        apply integral_congr_ae
        filter_upwards [htestValue] with point hpoint
        rw [hpoint]
      _ = ∫ point in ball center radius, source point (EllipticPdes.H1Graph.gradL function.val point) * test point :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hdomain hinside
          (fun point hpoint => by rw [htestZero point hpoint.2, mul_zero])
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hgradient] with point hpoint
        rw [hpoint]
  have h := hequation globalTest
  rwa [hfluxIntegral, hvalueIntegral, hsourceIntegral] at h

end

end JSPPenrose.CoupledWarp
