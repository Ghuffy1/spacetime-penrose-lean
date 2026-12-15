module

public import JSPPenrose.NonlinearEvansEnergy
public import EllipticPdes.Analysis.LpExtendByZero

/-!
L2 vector fluxes are transported between whole-space and local weak
equations. The H01 equation follows by the existing test-graph density.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem vector_flux_equation_of_test_functions
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ (flux point) (gradient test point)) = 0) :
    ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  let components := EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region) flux
  have hflux : vectorOfClasses components = flux :=
    (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm_apply_apply flux
  have htest (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (htest : IsTestFn region test) :
      (∑ index, inner ℝ (components index) (htest.testGraph index.succ)) =
        inner ℝ (0 : L2D region) (htest.testGraph 0) := by
    rw [← vectorOfClasses_inner, hflux, inner_zero_left]
    have hgradient : vectorOfClasses (fun index => htest.testGraph index.succ) =ᵐ[volume.restrict region]
        gradient test := by
      filter_upwards [vectorOfClasses_ae (fun index => htest.testGraph index.succ),
        ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)] with point hvector hcomponents
      rw [hvector]
      ext index
      change htest.testGraph index.succ point = _
      rw [IsTestFn.testGraph_succ, hcomponents index]
      simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right test point (EuclideanSpace.single index 1)).symm
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (hweak test htest)
    filter_upwards [hgradient] with point hpoint
    rw [hpoint]
  intro test
  have h := weak_form_of_test_functions components (0 : L2D region) htest test
  rwa [inner_zero_left, ← vectorOfClasses_inner, hflux] at h

theorem vector_flux_equation_of_whole_tests
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : MeasurableSet region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (representative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hflux : flux =ᵐ[volume.restrict region] representative)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ, IsTestFn region test →
      (∫ point, inner ℝ (representative point) (gradient test point)) = 0) :
    ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  apply vector_flux_equation_of_test_functions flux
  intro test htest
  calc
    _ = ∫ point in region, inner ℝ (representative point) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hflux] with point hpoint
      rw [hpoint]
    _ = ∫ point, inner ℝ (representative point) (gradient test point) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro point hpoint
      have hzero : fderiv ℝ test point = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hpoint (htest.tsupport_subset h))
      simp only [gradient, hzero, map_zero, inner_zero_right]
    _ = 0 := hweak test htest

theorem extend_vector_flux_equation
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : MeasurableSet region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ (flux point) (gradient test point)) =
        ∫ point in region, source point * test point) :
    let extended := ((memLp_indicator_iff_restrict hregion.nullMeasurableSet).mpr
      (Lp.memLp flux)).toLp
        (region.indicator (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)))
    ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ, IsTestFn region test →
      (∫ point, inner ℝ (extended point) (gradient test point)) =
        ∫ point, region.indicator source point * test point := by
  intro extended test htest
  have hextended : extended =ᵐ[volume]
      region.indicator (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)) :=
    MemLp.coeFn_toLp _
  calc
    _ = ∫ point, region.indicator (fun point => inner ℝ (flux point) (gradient test point)) point := by
      apply integral_congr_ae
      filter_upwards [hextended] with point hpoint
      rw [hpoint]
      by_cases hmem : point ∈ region
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, inner_zero_left]
    _ = ∫ point in region, inner ℝ (flux point) (gradient test point) := integral_indicator hregion
    _ = ∫ point in region, source point * test point := hweak test htest
    _ = _ := by
      rw [← integral_indicator (f := fun point => source point * test point) hregion]
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        change region.indicator (fun other => source other * test other) point =
          region.indicator source point * test point
        by_cases hmem : point ∈ region
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]

end

end JSPPenrose.NonlinearEvans
