module

public import JSPPenrose.WeakDivergenceDilation
public import JSPPenrose.DilationSourceNorm

/-!
An actual divergence-form solution stays an actual divergence-form
solution after positive spatial dilation. The coefficient is pulled back
without a factor, and the flux, forcing and weak gradient acquire the
same factor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private theorem test_vector_flux_identity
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

theorem exists_dilated_elliptic_equation
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (graph : H1amb (positiveAffineEquiv center hscale '' region))
    (hgraph : graph ∈ W12 (positiveAffineEquiv center hscale '' region))
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2
      (volume.restrict (positiveAffineEquiv center hscale '' region)))
    (ellipticity coefficientBound : ℝ)
    (hcoercive : ∀ᵐ point ∂volume.restrict (positiveAffineEquiv center hscale '' region), ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict (positiveAffineEquiv center hscale '' region),
      ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict (positiveAffineEquiv center hscale '' region)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (positiveAffineEquiv center hscale '' region),
      inner ℝ flux (vectorOfClasses (fun index =>
        (test : H1amb (positiveAffineEquiv center hscale '' region)) index.succ)) = 0) :
    ∃ (dilatedGraph : H1amb region) (dilatedFlux dilatedForcing :
        Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)),
      dilatedGraph ∈ W12 region ∧
      ((dilatedGraph 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        fun point => graph 0 (positiveAffineEquiv center hscale point)) ∧
      (∀ index : Fin dimension, (dilatedGraph index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] fun point => scale * graph index.succ (positiveAffineEquiv center hscale point)) ∧
      (dilatedForcing =ᵐ[volume.restrict region]
        fun point => scale • forcing (positiveAffineEquiv center hscale point)) ∧
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient (positiveAffineEquiv center hscale point) vector) vector) ∧
      (∀ᵐ point ∂volume.restrict region, ‖coefficient (positiveAffineEquiv center hscale point)‖ ≤ coefficientBound) ∧
      (dilatedFlux =ᵐ[volume.restrict region] fun point =>
        coefficient (positiveAffineEquiv center hscale point)
          (vectorOfClasses (fun index => dilatedGraph index.succ) point) - dilatedForcing point) ∧
      ∀ test : H01 region,
        inner ℝ dilatedFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  obtain ⟨dilatedGraph, hdilatedGraph, hvalue, hderivative⟩ :=
    exists_dilated_weak_graph center hscale region graph hgraph
  obtain ⟨dilatedFlux, hfluxPullback, hdilatedWeak⟩ := exists_dilated_divergence_equation
    center hscale region flux (test_vector_flux_identity flux hweak)
  obtain ⟨dilatedForcing, hforcingPullback⟩ := exists_dilated_vector_flux center hscale region forcing
  have hcoercivePullback := ae_comp_positiveAffineEquiv volume center hscale region hcoercive
  have hboundPullback := ae_comp_positiveAffineEquiv volume center hscale region hbound
  refine ⟨dilatedGraph, dilatedFlux, dilatedForcing, hdilatedGraph, hvalue, hderivative,
    hforcingPullback, hcoercivePullback, hboundPullback, ?_, hdilatedWeak⟩
  have hgradientPullback := ae_comp_positiveAffineEquiv volume center hscale region
    (vectorOfClasses_ae (fun index => graph index.succ))
  have hfluxOriginal := ae_comp_positiveAffineEquiv volume center hscale region hflux
  filter_upwards [hfluxPullback, hforcingPullback, hgradientPullback, hfluxOriginal,
    vectorOfClasses_ae (fun index => dilatedGraph index.succ), ae_all_iff.mpr hderivative]
    with point hfluxAt hforcingAt hgradientAt horiginalAt hdilatedAt hcomponents
  have hvector : vectorOfClasses (fun index => dilatedGraph index.succ) point =
      scale • vectorOfClasses (fun index => graph index.succ) (positiveAffineEquiv center hscale point) := by
    rw [hdilatedAt, hgradientAt]
    ext index
    exact hcomponents index
  rw [hfluxAt, hforcingAt, hvector, horiginalAt, map_smul, smul_sub]

theorem dilated_equation_source_six
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (center : EuclideanSpace ℝ (Fin 3)) {scale : ℝ} (hscale : 0 < scale)
    (region : Set (EuclideanSpace ℝ (Fin 3)))
    (forcing : Lp V 2 (volume.restrict (positiveAffineEquiv center hscale '' region)))
    (hforcing : MemLp forcing 6 (volume.restrict (positiveAffineEquiv center hscale '' region)))
    (dilated : Lp V 2 (volume.restrict region))
    (hformula : dilated =ᵐ[volume.restrict region]
      fun point => scale • forcing (positiveAffineEquiv center hscale point)) :
    MemLp dilated 6 (volume.restrict region) ∧
      (eLpNorm dilated 6 (volume.restrict region)).toReal = scale ^ (1 / 2 : ℝ) *
        (eLpNorm forcing 6 (volume.restrict (positiveAffineEquiv center hscale '' region))).toReal :=
  six_norm_bound_after_dilation center hscale region forcing hforcing dilated hformula

end

end JSPPenrose.NonlinearEvans
