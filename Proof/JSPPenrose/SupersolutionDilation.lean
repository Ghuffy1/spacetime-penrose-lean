module

public import JSPPenrose.WeakDivergenceDilation
public import JSPPenrose.DilationSourceNorm
public import JSPPenrose.DeGiorgiSupersolutionForcing

/-! Positive spatial dilation preserves the original one-sided flux inequality. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionSupersolutionDilation {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem weak_supersolution_comp_positiveAffine
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hweak : ∀ test : EllipticPdes.testFunctions (positiveAffineEquiv center hscale '' region),
      (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in positiveAffineEquiv center hscale '' region,
        inner ℝ (flux point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) :
    ∀ test : EllipticPdes.testFunctions region, (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in region, inner ℝ (scale • flux (positiveAffineEquiv center hscale point))
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
  intro test htest
  let transform := positiveAffineEquiv center hscale
  let transformHomeomorph := (Homeomorph.smul (Units.mk0 scale hscale.ne')).trans
    (Homeomorph.addLeft center)
  let pulled := (test : EuclideanSpace ℝ (Fin dimension) → ℝ) ∘ transform.symm
  have hpulled : IsTestFn (transform '' region) pulled := by
    refine ⟨test.property.1.comp (contDiff_positiveAffineEquiv_inverse center hscale),
      test.property.2.1.comp_homeomorph transformHomeomorph.symm, ?_⟩
    change tsupport ((test : EuclideanSpace ℝ (Fin dimension) → ℝ) ∘ transformHomeomorph.symm) ⊆
      transform '' region
    rw [tsupport_comp_homeomorph]
    intro point hpoint
    exact ⟨transform.symm point, test.property.2.2 hpoint, transform.apply_symm_apply point⟩
  have hgradient (point : EuclideanSpace ℝ (Fin dimension)) :
      gradient pulled point = scale⁻¹ • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
        (transform.symm point) := by
    ext index
    have hleft : gradient pulled point index = partialD index pulled point := by
      simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right pulled point (EuclideanSpace.single index 1))
    have hright : gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (transform.symm point) index =
        partialD index (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (transform.symm point) := by
      simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
          (transform.symm point) (EuclideanSpace.single index 1))
    change gradient pulled point index = scale⁻¹ *
      gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (transform.symm point) index
    rw [hleft, hright]
    exact partialD_comp_positiveAffine_inverse center hscale
      (test : EuclideanSpace ℝ (Fin dimension) → ℝ) test.property.1 index point
  have hintegrand : (fun point => inner ℝ (scale • flux (transform point))
      (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
      (fun point => scale ^ (2 : ℕ) * inner ℝ (flux point) (gradient pulled point)) ∘ transform := by
    funext point
    simp only [Function.comp_apply, hgradient, transform.symm_apply_apply,
      real_inner_smul_left, real_inner_smul_right]
    field_simp [hscale.ne']
  rw [hintegrand]
  change 0 ≤ ∫ point in region,
    (fun other => scale ^ (2 : ℕ) * inner ℝ (flux other) (gradient pulled other))
      (positiveAffineEquiv center hscale point)
  have hchange := setIntegral_comp_positiveAffineEquiv (F := ℝ) center hscale region
    (fun point => scale ^ (2 : ℕ) * inner ℝ (flux point) (gradient pulled point))
  rw [hchange, integral_const_mul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hscale.le _))
    (mul_nonneg (sq_nonneg scale) (hweak ⟨pulled, hpulled⟩ (fun point => htest (transform.symm point))))

theorem exists_dilated_supersolution_data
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
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) + forcing point)
    (hweak : ∀ test : EllipticPdes.testFunctions (positiveAffineEquiv center hscale '' region),
      (∀ point, 0 ≤ test point) →
      0 ≤ ∫ point in positiveAffineEquiv center hscale '' region,
        inner ℝ (flux point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) :
    ∃ (dilatedGraph : H1amb region) (dilatedFlux dilatedForcing :
        Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)),
      dilatedGraph ∈ W12 region ∧
      ((dilatedGraph 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region]
        fun point => graph 0 (positiveAffineEquiv center hscale point)) ∧
      (dilatedForcing =ᵐ[volume.restrict region]
        fun point => scale • forcing (positiveAffineEquiv center hscale point)) ∧
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤
          inner ℝ (coefficient (positiveAffineEquiv center hscale point) vector) vector) ∧
      (∀ᵐ point ∂volume.restrict region, ‖coefficient (positiveAffineEquiv center hscale point)‖ ≤ coefficientBound) ∧
      (dilatedFlux =ᵐ[volume.restrict region] fun point =>
        coefficient (positiveAffineEquiv center hscale point)
          (vectorOfClasses (fun index => dilatedGraph index.succ) point) + dilatedForcing point) ∧
      (∀ test : EllipticPdes.testFunctions region, (∀ point, 0 ≤ test point) →
        0 ≤ ∫ point in region, inner ℝ (dilatedFlux point)
          (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) := by
  obtain ⟨dilatedGraph, hdilatedGraph, hvalue, hderivative⟩ :=
    exists_dilated_weak_graph center hscale region graph hgraph
  obtain ⟨dilatedFlux, hfluxPullback⟩ := exists_dilated_vector_flux center hscale region flux
  obtain ⟨dilatedForcing, hforcingPullback⟩ := exists_dilated_vector_flux center hscale region forcing
  have hcoercivePullback := ae_comp_positiveAffineEquiv volume center hscale region hcoercive
  have hboundPullback := ae_comp_positiveAffineEquiv volume center hscale region hbound
  refine ⟨dilatedGraph, dilatedFlux, dilatedForcing, hdilatedGraph, hvalue, hforcingPullback,
    hcoercivePullback, hboundPullback, ?_, ?_⟩
  · have hgradientPullback := ae_comp_positiveAffineEquiv volume center hscale region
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
    rw [hfluxAt, hforcingAt, hvector, horiginalAt, map_smul, smul_add]
  · intro test htest
    have h := weak_supersolution_comp_positiveAffine center hscale region flux hweak test htest
    have hequal : (∫ point in region, inner ℝ (dilatedFlux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
        ∫ point in region, inner ℝ (scale • flux (positiveAffineEquiv center hscale point))
          (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
      apply integral_congr_ae
      filter_upwards [hfluxPullback] with point hpoint
      rw [hpoint]
    rw [hequal]
    exact h

end

end JSPPenrose.NonlinearEvans
