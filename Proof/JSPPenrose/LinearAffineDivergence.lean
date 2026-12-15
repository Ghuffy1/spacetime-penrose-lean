module

public import JSPPenrose.LinearAffineWeakGraph
public import JSPPenrose.LocalL2FluxEquation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
An invertible affine change of variables transports an actual W12
divergence equation. The transformed coefficient is L⁻¹ A L⁻ᵀ and the
transformed vector source is L⁻¹ F. The determinant multiplier in the
test integral is supplied by the affine volume formula.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin dimension)

private theorem ae_comp_linearAffine
    (linear : V ≃L[ℝ] V) (center : V) (region : Set V)
    {predicate : V → Prop}
    (hpredicate : ∀ᵐ point ∂volume.restrict
      (linearAffineHomeomorph linear center '' region), predicate point) :
    ∀ᵐ point ∂volume.restrict region,
      predicate (linearAffineHomeomorph linear center point) := by
  apply (linearAffineHomeomorph linear center).toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp
  change ∀ᵐ x ∂Measure.map (linearAffineHomeomorph linear center) (volume.restrict region), predicate x
  rw [map_restrict_linearAffineHomeomorph]
  exact Measure.ae_smul_measure hpredicate _

theorem weak_divergence_comp_linearAffine
    (linear : V ≃L[ℝ] V) (center : V) (region : Set V)
    (flux : V → V)
    (hweak : ∀ test, IsTestFn (linearAffineHomeomorph linear center '' region) test →
      (∫ point in linearAffineHomeomorph linear center '' region,
        inner ℝ (flux point) (gradient test point)) = 0) :
    ∀ test, IsTestFn region test →
      (∫ point in region,
        inner ℝ (linear.symm (flux (linearAffineHomeomorph linear center point)))
          (gradient test point)) = 0 := by
  intro test htest
  let transform := linearAffineHomeomorph linear center
  let pulled := test ∘ transform.symm
  have hinverseFunction : (transform.symm : V → V) =
      (fun point => linear.symm (point - center)) :=
    funext (linearAffineHomeomorph_inverse linear center)
  have hinverse (point : V) : HasFDerivAt transform.symm (linear.symm : V →L[ℝ] V) point := by
    rw [hinverseFunction]
    exact (linear.symm.hasFDerivAt.comp point ((hasFDerivAt_id point).sub_const center)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hpulled : IsTestFn (transform '' region) pulled := by
    refine ⟨?_, htest.2.1.comp_homeomorph transform.symm, ?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞) (test ∘ transform.symm)
      rw [hinverseFunction]
      exact htest.1.comp (linear.symm.contDiff.comp (contDiff_id.sub contDiff_const))
    · change tsupport (test ∘ transform.symm) ⊆ transform '' region
      rw [tsupport_comp_eq_preimage test transform.symm]
      intro point hpoint
      exact ⟨transform.symm point, htest.2.2 hpoint, transform.apply_symm_apply point⟩
  have hderivative (point vector : V) :
      fderiv ℝ pulled point vector =
        fderiv ℝ test (transform.symm point) (linear.symm vector) := by
    exact congrArg (fun derivative : V →L[ℝ] ℝ => derivative vector)
      ((htest.1.differentiable (by simp) _).hasFDerivAt.comp point (hinverse point)).fderiv
  have hintegrand :
      (fun point => inner ℝ (linear.symm (flux (transform point))) (gradient test point)) =
        (fun point => inner ℝ (flux point) (gradient pulled point)) ∘ transform := by
    funext point
    simp only [Function.comp_apply, EllipticPdes.inner_gradient_right, hderivative,
      transform.symm_apply_apply]
  change (∫ point in region,
    inner ℝ (linear.symm (flux (transform point))) (gradient test point)) = 0
  rw [hintegrand]
  simpa only [transform, Function.comp_def, hweak pulled hpulled, smul_zero] using
    setIntegral_comp_linearAffineHomeomorph linear center region
      (fun point => inner ℝ (flux point) (gradient pulled point))

theorem exists_linear_affine_divergence_solution
    (linear : V ≃L[ℝ] V) (center : V) (region : Set V) (hregion : IsOpen region)
    (graph : H1amb (linearAffineHomeomorph linear center '' region))
    (hgraph : graph ∈ W12 (linearAffineHomeomorph linear center '' region))
    (coefficient : V → V →L[ℝ] V)
    (flux forcing : Lp V 2 (volume.restrict (linearAffineHomeomorph linear center '' region)))
    (hflux : flux =ᵐ[volume.restrict (linearAffineHomeomorph linear center '' region)]
      fun point => coefficient point (vectorOfClasses (fun index => graph index.succ) point) -
        forcing point)
    (hweak : ∀ test : H01 (linearAffineHomeomorph linear center '' region),
      inner ℝ flux (vectorOfClasses (fun index =>
        (test : H1amb (linearAffineHomeomorph linear center '' region)) index.succ)) = 0) :
    ∃ (transformed : H1amb region)
      (transformedFlux transformedForcing : Lp V 2 (volume.restrict region)),
      transformed ∈ W12 region ∧
      ((transformed 0 : V → ℝ) =ᵐ[volume.restrict region]
        fun point => graph 0 (linearAffineHomeomorph linear center point)) ∧
      ((vectorOfClasses (fun index => transformed index.succ) : V → V)
        =ᵐ[volume.restrict region] fun point =>
          (linear : V →L[ℝ] V).adjoint
            (vectorOfClasses (fun index => graph index.succ)
              (linearAffineHomeomorph linear center point))) ∧
      (transformedFlux =ᵐ[volume.restrict region] fun point =>
        linear.symm (flux (linearAffineHomeomorph linear center point))) ∧
      (transformedForcing =ᵐ[volume.restrict region] fun point =>
        linear.symm (forcing (linearAffineHomeomorph linear center point))) ∧
      (transformedFlux =ᵐ[volume.restrict region] fun point =>
        linear.symm (coefficient (linearAffineHomeomorph linear center point)
          ((linear.symm : V →L[ℝ] V).adjoint
            (vectorOfClasses (fun index => transformed index.succ) point))) -
          transformedForcing point) ∧
      ∀ test : H01 region,
        inner ℝ transformedFlux (vectorOfClasses (fun index =>
          (test : H1amb region) index.succ)) = 0 := by
  classical
  let transform := linearAffineHomeomorph linear center
  obtain ⟨transformed, htransformed, hvalue, hcomponents⟩ :=
    exists_linear_affine_weak_graph linear center region hregion graph hgraph
  have hfluxMem : MemLp (fun point => linear.symm (flux (transform point))) 2
      (volume.restrict region) :=
    (linear.symm : V →L[ℝ] V).comp_memLp'
      (memLp_comp_linearAffineHomeomorph linear center region (Lp.memLp flux))
  have hforcingMem : MemLp (fun point => linear.symm (forcing (transform point))) 2
      (volume.restrict region) :=
    (linear.symm : V →L[ℝ] V).comp_memLp'
      (memLp_comp_linearAffineHomeomorph linear center region (Lp.memLp forcing))
  let transformedFlux := hfluxMem.toLp (fun point => linear.symm (flux (transform point)))
  let transformedForcing := hforcingMem.toLp (fun point => linear.symm (forcing (transform point)))
  have htransformedFlux : transformedFlux =ᵐ[volume.restrict region]
      fun point => linear.symm (flux (transform point)) := hfluxMem.coeFn_toLp
  have htransformedForcing : transformedForcing =ᵐ[volume.restrict region]
      fun point => linear.symm (forcing (transform point)) := hforcingMem.coeFn_toLp
  have hvectorOriginal := ae_comp_linearAffine linear center region
    (vectorOfClasses_ae (fun index => graph index.succ))
  have hgradient :
      (vectorOfClasses (fun index => transformed index.succ) : V → V)
        =ᵐ[volume.restrict region] fun point =>
          (linear : V →L[ℝ] V).adjoint
            (vectorOfClasses (fun index => graph index.succ) (transform point)) := by
    filter_upwards [vectorOfClasses_ae (fun index => transformed index.succ),
      ae_all_iff.mpr hcomponents, hvectorOriginal] with point hnew hpartials hold
    rw [hnew, hold]
    ext index
    change transformed index.succ point = _
    rw [hpartials index]
    calc
      _ = inner ℝ (linear (EuclideanSpace.single index 1))
          (WithLp.toLp 2 (fun other => graph other.succ (transform point))) := by
        simp only [PiLp.inner_apply, Real.inner_apply, transform, linearAffineHomeomorph_apply]
      _ = inner ℝ (EuclideanSpace.single index 1)
          ((linear : V →L[ℝ] V).adjoint
            (WithLp.toLp 2 (fun other => graph other.succ (transform point)))) :=
        (ContinuousLinearMap.adjoint_inner_right (linear : V →L[ℝ] V) _ _).symm
      _ = _ := by
        simp only [EuclideanSpace.inner_single_left, map_one, one_mul, transform]
  have hinverseAdjoint (vector : V) :
      (linear.symm : V →L[ℝ] V).adjoint ((linear : V →L[ℝ] V).adjoint vector) = vector := by
    apply ext_inner_left ℝ
    intro other
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨transformed, transformedFlux, transformedForcing, htransformed, hvalue,
    hgradient, htransformedFlux, htransformedForcing, ?_, ?_⟩
  · have hpulledFlux := ae_comp_linearAffine linear center region hflux
    filter_upwards [htransformedFlux, htransformedForcing, hpulledFlux, hgradient]
      with point hfluxPoint hforcingPoint hsource hgradientPoint
    change transformedFlux point =
      linear.symm (coefficient (transform point)
        ((linear.symm : V →L[ℝ] V).adjoint
          (vectorOfClasses (fun index => transformed index.succ) point))) - transformedForcing point
    rw [hfluxPoint, hforcingPoint, hsource, hgradientPoint, hinverseAdjoint, map_sub]
  · have htestWeak : ∀ test : V → ℝ, IsTestFn (transform '' region) test →
        (∫ point in transform '' region, inner ℝ (flux point) (gradient test point)) = 0 := by
      intro test htest
      have htestGradient :
          vectorOfClasses (fun index => htest.testGraph index.succ)
            =ᵐ[volume.restrict (transform '' region)] gradient test := by
        filter_upwards [vectorOfClasses_ae (fun index => htest.testGraph index.succ),
          ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)]
          with point hvector hpartial
        rw [hvector]
        ext index
        change htest.testGraph index.succ point = _
        rw [IsTestFn.testGraph_succ, hpartial index]
        simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
          (EllipticPdes.inner_gradient_right test point (EuclideanSpace.single index 1)).symm
      have horiginal := hweak ⟨htest.testGraph, testGraph_mem_H01 htest⟩
      change inner ℝ flux (vectorOfClasses (fun index => htest.testGraph index.succ)) = 0 at horiginal
      rw [L2.inner_def] at horiginal
      calc
        _ = ∫ point in transform '' region,
            inner ℝ (flux point) (vectorOfClasses (fun index => htest.testGraph index.succ) point) := by
          apply integral_congr_ae
          filter_upwards [htestGradient] with point hpoint
          rw [hpoint]
        _ = 0 := horiginal
    apply vector_flux_equation_of_test_functions transformedFlux
    intro test htest
    calc
      _ = ∫ point in region,
          inner ℝ (linear.symm (flux (transform point))) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [htransformedFlux] with point hpoint
        rw [hpoint]
      _ = 0 := weak_divergence_comp_linearAffine linear center region flux htestWeak test htest

end

end JSPPenrose.NonlinearEvans
