module

public import JSPPenrose.WeakHessianSymmetry
public import JSPPenrose.LocalL2FluxEquation
public import EllipticPdes.Regularity.Local.WeakSolution
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
The fixed-axis equation is written as the Laplacian plus its axial correction.
Its genuine weak Hessian gives a divergence equation for the axial derivative.
The coefficient enters only through multiplication of an existing Hessian entry.
-/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ}

/-- The diagonal flux with axial coefficient `coefficient` and transverse coefficient one. -/
def derivativeFlux (axis : Fin dimension)
    (coefficient : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (point : EuclideanSpace ℝ (Fin dimension)) : EuclideanSpace ℝ (Fin dimension) :=
  WithLp.toLp 2 fun row =>
    (if row = axis then coefficient point else 1) *
      derivative point (EuclideanSpace.single row 1)

/-- Differentiation along the fixed axis uses weak Hessian symmetry and test derivatives. -/
theorem derivative_flux_equation
    (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (function : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (first : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (second : Fin dimension → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (hfirst : EllipticPdes.HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (axis : Fin dimension) (coefficient : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hequation : ∀ᵐ point ∂volume.restrict region,
      (∑ row, second row point (EuclideanSpace.single row 1)) +
        (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = 0) :
    ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∫ point, inner ℝ (derivativeFlux axis coefficient (second axis) point)
        (gradient test point)) = 0 := by
  classical
  let source : EuclideanSpace ℝ (Fin dimension) → ℝ := fun point =>
    -(∑ row, second row point (EuclideanSpace.single row 1))
  have hsource : LocallyIntegrableOn source region volume := by
    apply (locallyIntegrableOn_iff region.isOpen.isLocallyClosed).mpr
    intro compactSet hsubset hcompact
    apply Integrable.neg
    exact integrable_finsetSum _ fun row _ =>
      (hsecond row (EuclideanSpace.single row 1)).locallyIntegrableOn
        |>.integrableOn_compact_subset hsubset hcompact
  have hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∑ row, ∫ point, first row point * partialD row test point) =
        ∫ point, source point * test point := by
    intro test htest hcompact hsupport
    have hparts (row : Fin dimension) :
        (∫ point, first row point * partialD row test point) =
          -(∫ point, second row point (EuclideanSpace.single row 1) * test point) := by
      simpa only [partialD, smul_eq_mul, mul_comm] using
        (hsecond row (EuclideanSpace.single row 1)).integral_eq htest hcompact hsupport
    have hintegrable (row : Fin dimension) : Integrable
        (fun point => second row point (EuclideanSpace.single row 1) * test point) := by
      simpa only [smul_eq_mul, mul_comm] using
        (hsecond row (EuclideanSpace.single row 1)).locallyIntegrableOn
          |>.integrable_smul_of_tsupport_subset htest.continuous hcompact hsupport
    simp_rw [hparts]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun row _ => hintegrable row),
      ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by simp only [source, neg_mul, Finset.sum_mul]
  have hsymmetry : ∀ᵐ point ∂volume.restrict region,
      ∀ row, second row point (EuclideanSpace.single axis 1) =
        second axis point (EuclideanSpace.single row 1) :=
    ae_all_iff.mpr fun row =>
      weak_hessian_symmetry region function first second hfirst hsecond row axis
  have hflux : (fun point =>
      (WithLp.toLp 2 (fun row => second row point (EuclideanSpace.single axis 1)) :
        EuclideanSpace ℝ (Fin dimension)) + source point • EuclideanSpace.single axis 1)
      =ᵐ[volume.restrict region] derivativeFlux axis coefficient (second axis) := by
    filter_upwards [hsymmetry, hequation] with point hsymmetryPoint hequationPoint
    ext row
    simp only [PiLp.add_apply, PiLp.toLp_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, derivativeFlux]
    rw [hsymmetryPoint row]
    by_cases hrow : row = axis
    · subst row
      simp only [ite_true, mul_one]
      change second axis point (EuclideanSpace.single axis 1) + source point = _
      dsimp only [source]
      nlinarith
    · simp only [hrow, ite_false, mul_zero, add_zero, one_mul]
  intro test htest hcompact hsupport
  have hdifferentiated := differentiated_weak_flux_vector_equation region first second
    hsecond source hsource hweak axis test htest hcompact hsupport
  calc
    _ = ∫ point, inner ℝ
        ((WithLp.toLp 2 (fun row => second row point (EuclideanSpace.single axis 1)) :
          EuclideanSpace ℝ (Fin dimension)) + source point • EuclideanSpace.single axis 1)
        (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hflux] with point hpoint
      by_cases hmem : point ∈ region
      · rw [hpoint hmem]
      · have hzero : fderiv ℝ test point = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h => hmem (hsupport h))
        simp only [gradient, hzero, map_zero, inner_zero_right]
    _ = 0 := hdifferentiated

/-- A bounded measurable axial coefficient gives an L2 flux and the H01 weak equation. -/
theorem exists_derivative_graph_and_flux
    (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (function : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (first : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (second : Fin dimension → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (hfirst : EllipticPdes.HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (hfirstLp : ∀ row, MemLp (first row) 2 (volume.restrict region))
    (hsecondLp : ∀ row column,
      MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict region))
    (axis : Fin dimension) (coefficient : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hcoefficient : AEStronglyMeasurable coefficient (volume.restrict region))
    (bound : ℝ) (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ bound)
    (hequation : ∀ᵐ point ∂volume.restrict region,
      (∑ row, second row point (EuclideanSpace.single row 1)) +
        (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = 0) :
    ∃ graph : H1amb (region : Set (EuclideanSpace ℝ (Fin dimension))),
      graph ∈ W12 (region : Set (EuclideanSpace ℝ (Fin dimension))) ∧
      (fun point => (graph 0 : L2D (region : Set (EuclideanSpace ℝ (Fin dimension)))) point)
        =ᵐ[volume.restrict region] first axis ∧
      (∀ row, (fun point =>
        (graph row.succ : L2D (region : Set (EuclideanSpace ℝ (Fin dimension)))) point)
          =ᵐ[volume.restrict region]
            fun point => second axis point (EuclideanSpace.single row 1)) ∧
      ∃ flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region),
        (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
          =ᵐ[volume.restrict region] derivativeFlux axis coefficient (second axis) ∧
        ∀ test : H01 (region : Set (EuclideanSpace ℝ (Fin dimension))),
          inner ℝ flux (NonlinearEvans.vectorOfClasses
            (fun row => (test : H1amb (region : Set (EuclideanSpace ℝ (Fin dimension))))
              row.succ)) = 0 := by
  classical
  have hgradient : HasWeakGradOn (region : Set (EuclideanSpace ℝ (Fin dimension)))
      (first axis) (fun row point => second axis point (EuclideanSpace.single row 1)) := by
    intro test htest hcompact hsupport row
    calc
      _ = ∫ point, first axis point * partialD row test point := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hmem
        have hzero : fderiv ℝ test point = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h => hmem (hsupport h))
        simp only [partialD, hzero, ContinuousLinearMap.zero_apply, mul_zero]
      _ = -(∫ point, second axis point (EuclideanSpace.single row 1) * test point) := by
        simpa only [partialD, smul_eq_mul, mul_comm] using
          (hsecond axis (EuclideanSpace.single row 1)).integral_eq htest hcompact hsupport
      _ = -(∫ point in region,
          second axis point (EuclideanSpace.single row 1) * test point) := by
        congr 1
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hmem
        rw [image_eq_zero_of_notMem_tsupport (fun h => hmem (hsupport h)), mul_zero]
  let graph : H1amb (region : Set (EuclideanSpace ℝ (Fin dimension))) :=
    WithLp.toLp 2 (Fin.cons ((hfirstLp axis).toLp (first axis))
      fun row => (hsecondLp axis row).toLp
        (fun point => second axis point (EuclideanSpace.single row 1)))
  have hgraph : graph ∈ W12 (region : Set (EuclideanSpace ℝ (Fin dimension))) :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (hfirstLp axis)
      (hsecondLp axis) hgradient
  have hcoefficientLp : MemLp coefficient ∞ (volume.restrict region) :=
    memLp_top_of_bound hcoefficient bound hbound
  have hfluxLp : MemLp (derivativeFlux axis coefficient (second axis))
      2 (volume.restrict region) := by
    apply MemLp.of_eval_piLp
    intro row
    by_cases hrow : row = axis
    · subst row
      simpa only [derivativeFlux, PiLp.toLp_apply, ite_true] using
        hcoefficientLp.fun_mul (hsecondLp axis axis)
    · simpa only [derivativeFlux, PiLp.toLp_apply, hrow, ite_false, one_mul] using
        hsecondLp axis row
  let flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region) :=
    hfluxLp.toLp (derivativeFlux axis coefficient (second axis))
  have hfluxAE : (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
      =ᵐ[volume.restrict region] derivativeFlux axis coefficient (second axis) :=
    hfluxLp.coeFn_toLp
  refine ⟨graph, hgraph, ?_, ?_, flux, hfluxAE, ?_⟩
  · simpa only [graph, PiLp.toLp_apply, Fin.cons_zero] using (hfirstLp axis).coeFn_toLp
  · intro row
    simpa only [graph, PiLp.toLp_apply, Fin.cons_succ] using (hsecondLp axis row).coeFn_toLp
  · apply NonlinearEvans.vector_flux_equation_of_whole_tests region.isOpen.measurableSet
      flux (derivativeFlux axis coefficient (second axis)) hfluxAE
    intro test htest
    exact derivative_flux_equation region function first second hfirst hsecond axis coefficient
      hequation test htest.1 htest.2.1 htest.2.2

end

end JSPPenrose.FixedAxis
