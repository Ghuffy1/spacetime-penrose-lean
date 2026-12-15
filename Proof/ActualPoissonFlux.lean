module

public import JSPPenrose.FixedAxisWeakDerivative

/-! Every weak first derivative satisfies the differentiated Poisson divergence equation. -/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open NonlinearEvans
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_poisson_derivative_graph_and_flux
    (region : Opens SpatialPoint)
    (function : SpatialPoint → ℝ)
    (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hfirst : EllipticPdes.HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (hfirstLp : ∀ row, MemLp (first row) 2 (volume.restrict region))
    (hsecondLp : ∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
      2 (volume.restrict region)) (direction : SpatialIndex) :
    ∃ graph : H1amb (region : Set SpatialPoint),
      graph ∈ W12 (region : Set SpatialPoint) ∧
      ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] first direction) ∧
      (∀ row, (graph row.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        fun point => second direction point (EuclideanSpace.single row 1)) ∧
      ∃ (source : L2D (region : Set SpatialPoint))
        (flux forcing : Lp SpatialPoint 2 (volume.restrict region)),
        ((source : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          fun point => -(∑ row, second row point (EuclideanSpace.single row 1))) ∧
        (forcing =ᵐ[volume.restrict region]
          fun point => -(source point • EuclideanSpace.single direction 1)) ∧
        (flux =ᵐ[volume.restrict region] fun point =>
          vectorOfClasses (fun row => graph row.succ) point - forcing point) ∧
        (∀ test : H01 (region : Set SpatialPoint),
          inner ℝ flux (vectorOfClasses (fun row => (test : H1amb (region : Set SpatialPoint)) row.succ)) = 0) := by
  classical
  let sourceValue : SpatialPoint → ℝ := fun point =>
    -(∑ row, second row point (EuclideanSpace.single row 1))
  have hsourceLp : MemLp sourceValue 2 (volume.restrict region) :=
    (memLp_finsetSum _ (fun row _ => hsecondLp row row)).neg
  have hsourceLocal : LocallyIntegrableOn sourceValue region volume := by
    apply (locallyIntegrableOn_iff region.isOpen.isLocallyClosed).mpr
    intro compact hsubset hcompact
    apply Integrable.neg
    exact integrable_finsetSum _ fun row _ =>
      (hsecond row (EuclideanSpace.single row 1)).locallyIntegrableOn
        |>.integrableOn_compact_subset hsubset hcompact
  have hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∑ row, ∫ point, first row point * partialD row test point) =
        ∫ point, sourceValue point * test point := by
    intro test htest hcompact hsupport
    have hparts (row : SpatialIndex) :
        (∫ point, first row point * partialD row test point) =
          -(∫ point, second row point (EuclideanSpace.single row 1) * test point) := by
      simpa only [partialD, smul_eq_mul, mul_comm] using
        (hsecond row (EuclideanSpace.single row 1)).integral_eq htest hcompact hsupport
    have hintegrable (row : SpatialIndex) : Integrable
        (fun point => second row point (EuclideanSpace.single row 1) * test point) := by
      simpa only [smul_eq_mul, mul_comm] using
        (hsecond row (EuclideanSpace.single row 1)).locallyIntegrableOn
          |>.integrable_smul_of_tsupport_subset htest.continuous hcompact hsupport
    simp_rw [hparts]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun row _ => hintegrable row), ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by simp only [sourceValue, neg_mul, Finset.sum_mul]
  have hgradient : HasWeakGradOn (region : Set SpatialPoint) (first direction)
      (fun row point => second direction point (EuclideanSpace.single row 1)) := by
    intro test htest hcompact hsupport row
    calc
      _ = ∫ point, first direction point * partialD row test point := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have hzero := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (hsupport h))
        simp only [partialD, hzero, ContinuousLinearMap.zero_apply, mul_zero]
      _ = -(∫ point, second direction point (EuclideanSpace.single row 1) * test point) := by
        simpa only [partialD, smul_eq_mul, mul_comm] using
          (hsecond direction (EuclideanSpace.single row 1)).integral_eq htest hcompact hsupport
      _ = -(∫ point in region, second direction point (EuclideanSpace.single row 1) * test point) := by
        congr 1
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h)), mul_zero]
  let graph : H1amb (region : Set SpatialPoint) := WithLp.toLp 2
    (Fin.cons ((hfirstLp direction).toLp (first direction)) fun row =>
      (hsecondLp direction row).toLp (fun point => second direction point (EuclideanSpace.single row 1)))
  have hgraph : graph ∈ W12 (region : Set SpatialPoint) :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (hfirstLp direction) (hsecondLp direction) hgradient
  have hpartials (row : SpatialIndex) : (graph row.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => second direction point (EuclideanSpace.single row 1) := by
    simpa only [graph, PiLp.toLp_apply, Fin.cons_succ] using (hsecondLp direction row).coeFn_toLp
  let source := hsourceLp.toLp sourceValue
  have hsourceAE : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict region] sourceValue := hsourceLp.coeFn_toLp
  let forcingValue : SpatialPoint → SpatialPoint := fun point =>
    -(sourceValue point • EuclideanSpace.single direction 1)
  have hforcingLp : MemLp forcingValue 2 (volume.restrict region) := by
    apply MemLp.of_eval_piLp
    intro row
    apply ((hsourceLp.mul_const (if row = direction then 1 else 0)).neg).ae_eq
    exact Filter.Eventually.of_forall fun point => by
      simp [forcingValue, PiLp.single_apply]
  let forcing := hforcingLp.toLp forcingValue
  have hforcingAE : forcing =ᵐ[volume.restrict region] forcingValue := hforcingLp.coeFn_toLp
  let fluxValue := fun point =>
    WithLp.toLp 2 (fun row => second direction point (EuclideanSpace.single row 1)) - forcingValue point
  have hrowLp : MemLp (fun point =>
      (WithLp.toLp 2 (fun row => second direction point (EuclideanSpace.single row 1)) : SpatialPoint))
      2 (volume.restrict region) := by
    apply MemLp.of_eval_piLp
    intro row
    exact hsecondLp direction row
  have hfluxLp : MemLp fluxValue 2 (volume.restrict region) :=
    hrowLp.sub hforcingLp
  let flux := hfluxLp.toLp fluxValue
  have hfluxAE : flux =ᵐ[volume.restrict region] fluxValue := hfluxLp.coeFn_toLp
  refine ⟨graph, hgraph, ?_, hpartials, source, flux, forcing, hsourceAE, ?_, ?_, ?_⟩
  · simpa only [graph, PiLp.toLp_apply, Fin.cons_zero] using (hfirstLp direction).coeFn_toLp
  · filter_upwards [hforcingAE, hsourceAE] with point hforcingPoint hsourcePoint
    rw [hforcingPoint, hsourcePoint]
  · filter_upwards [hfluxAE, hforcingAE, NonlinearEvans.vectorOfClasses_ae
      (fun row => graph row.succ), ae_all_iff.mpr hpartials] with point hfluxPoint hforcingPoint hvector hentries
    rw [hfluxPoint, hforcingPoint, hvector]
    unfold fluxValue
    congr 1
    ext row
    exact (hentries row).symm
  · apply NonlinearEvans.vector_flux_equation_of_whole_tests region.isOpen.measurableSet flux fluxValue hfluxAE
    intro test htest
    have hsymmetry := ae_all_iff.mpr fun row =>
      weak_hessian_symmetry region function first second hfirst hsecond row direction
    have hidentity : fluxValue =ᵐ[volume.restrict region] fun point =>
        (WithLp.toLp 2 (fun row => second row point (EuclideanSpace.single direction 1)) : SpatialPoint) +
          sourceValue point • EuclideanSpace.single direction 1 := by
      filter_upwards [hsymmetry] with point hpoint
      simp only [fluxValue, forcingValue, sub_neg_eq_add]
      congr 1
      ext row
      exact (hpoint row).symm
    have htested := differentiated_weak_flux_vector_equation region first second hsecond
      sourceValue hsourceLocal hweak direction test htest.1 htest.2.1 htest.2.2
    apply (integral_congr_ae ?_).trans htested
    filter_upwards [ae_imp_of_ae_restrict hidentity] with point hpoint
    by_cases hmem : point ∈ region
    · rw [hpoint hmem]
    · have hzero : fderiv ℝ test point = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hmem (htest.2.2 h))
      simp only [gradient, hzero, map_zero, inner_zero_right]

end

end JSPPenrose.FixedAxis
