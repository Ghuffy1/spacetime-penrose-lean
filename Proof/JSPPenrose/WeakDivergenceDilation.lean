module

public import JSPPenrose.LocalW12Dilation
public import JSPPenrose.LocalL2FluxEquation

/-!
The divergence weak equation transforms under an affine dilation with
forcing multiplied by the spatial scale. The test identity is proved
before extending it to the actual H01 test space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem weak_divergence_comp_positiveAffine
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (flux : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hweak : ∀ test, IsTestFn (positiveAffineEquiv center hscale '' region) test →
      (∫ point in positiveAffineEquiv center hscale '' region,
        inner ℝ (flux point) (gradient test point)) = 0) :
    ∀ test, IsTestFn region test →
      (∫ point in region, inner ℝ (scale • flux (positiveAffineEquiv center hscale point))
        (gradient test point)) = 0 := by
  intro test htest
  let transform := positiveAffineEquiv center hscale
  let transformHomeomorph := (Homeomorph.smul (Units.mk0 scale hscale.ne')).trans
    (Homeomorph.addLeft center)
  let pulled := test ∘ transform.symm
  have hpulled : IsTestFn (transform '' region) pulled := by
    refine ⟨htest.1.comp (contDiff_positiveAffineEquiv_inverse center hscale),
      htest.2.1.comp_homeomorph transformHomeomorph.symm, ?_⟩
    change tsupport (test ∘ transformHomeomorph.symm) ⊆ transform '' region
    rw [tsupport_comp_homeomorph]
    intro point hpoint
    exact ⟨transform.symm point, htest.2.2 hpoint, transform.apply_symm_apply point⟩
  have hgradient (point : EuclideanSpace ℝ (Fin dimension)) :
      gradient pulled point = scale⁻¹ • gradient test (transform.symm point) := by
    ext index
    have hleft : gradient pulled point index = partialD index pulled point := by
      simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right pulled point (EuclideanSpace.single index 1))
    have hright : gradient test (transform.symm point) index = partialD index test (transform.symm point) := by
      simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
        (EllipticPdes.inner_gradient_right test (transform.symm point) (EuclideanSpace.single index 1))
    change gradient pulled point index = scale⁻¹ * gradient test (transform.symm point) index
    rw [hleft, hright]
    exact partialD_comp_positiveAffine_inverse center hscale test htest.1 index point
  have hintegrand : (fun point => inner ℝ (scale • flux (transform point)) (gradient test point)) =
      (fun point => scale ^ 2 * inner ℝ (flux point) (gradient pulled point)) ∘ transform := by
    funext point
    simp only [Function.comp_apply, hgradient, transform.symm_apply_apply,
      real_inner_smul_left, real_inner_smul_right]
    field_simp [hscale.ne']
    <;> ring
  rw [hintegrand]
  change (∫ point in region,
    (fun other => scale ^ 2 * inner ℝ (flux other) (gradient pulled other))
      (positiveAffineEquiv center hscale point)) = 0
  have hchange := setIntegral_comp_positiveAffineEquiv (F := ℝ) center hscale region
    (fun other => scale ^ 2 * inner ℝ (flux other) (gradient pulled other))
  simp only [integral_const_mul, hweak pulled hpulled, mul_zero, smul_zero] at hchange
  rw [integral_const_mul]
  exact hchange

theorem exists_dilated_vector_flux
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2
      (volume.restrict (positiveAffineEquiv center hscale '' region))) :
    ∃ dilated : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region),
      dilated =ᵐ[volume.restrict region]
        fun point => scale • flux (positiveAffineEquiv center hscale point) := by
  have hmem : MemLp (fun point => scale • flux (positiveAffineEquiv center hscale point))
      2 (volume.restrict region) :=
    (memLp_comp_positiveAffineEquiv volume center hscale region (Lp.memLp flux)).const_smul scale
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

theorem exists_dilated_divergence_equation
    {dimension : ℕ} (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2
      (volume.restrict (positiveAffineEquiv center hscale '' region)))
    (hweak : ∀ test, IsTestFn (positiveAffineEquiv center hscale '' region) test →
      (∫ point in positiveAffineEquiv center hscale '' region,
        inner ℝ (flux point) (gradient test point)) = 0) :
    ∃ dilated : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region),
      (dilated =ᵐ[volume.restrict region]
        fun point => scale • flux (positiveAffineEquiv center hscale point)) ∧
      ∀ test : H01 region,
        inner ℝ dilated (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  obtain ⟨dilated, hdilated⟩ := exists_dilated_vector_flux center hscale region flux
  refine ⟨dilated, hdilated, ?_⟩
  apply vector_flux_equation_of_test_functions dilated
  intro test htest
  calc
    _ = ∫ point in region, inner ℝ (scale • flux (positiveAffineEquiv center hscale point))
        (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hdilated] with point hpoint
      rw [hpoint]
    _ = 0 := weak_divergence_comp_positiveAffine center hscale region flux hweak test htest

end

end JSPPenrose.NonlinearEvans
