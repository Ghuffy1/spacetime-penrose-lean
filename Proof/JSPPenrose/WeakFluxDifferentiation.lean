module

public import JSPPenrose.WeakDivergenceRealization
public import EllipticPdes.Regularity.DifferentiatedEquation

/-!
Differentiating a weak divergence equation transfers the scalar forcing
into a divergence forcing vector. No derivative of the scalar forcing
is required. The flux derivatives are actual weak derivatives.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem differentiated_weak_flux_equation
    {dimension : ℕ} (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (flux : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : Fin dimension → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (hderivative : ∀ row, EllipticPdes.HasWeakFDerivOn region (flux row) (derivative row) volume)
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∑ row, ∫ point, flux row point * partialD row test point) =
        ∫ point, source point * test point)
    (direction : Fin dimension) :
    ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∑ row, ∫ point,
        derivative row point (EuclideanSpace.single direction 1) * partialD row test point) +
          (∫ point, source point * partialD direction test point) = 0 := by
  intro test htest hcompact hsupport
  obtain ⟨hpartial, hpartialCompact, hpartialSupport⟩ :=
    isTest_partialD htest hcompact hsupport direction
  have htested := hweak (partialD direction test) hpartial hpartialCompact hpartialSupport
  have hparts (row : Fin dimension) :
      (∫ point, flux row point * partialD row (partialD direction test) point) =
        -(∫ point, derivative row point (EuclideanSpace.single direction 1) * partialD row test point) := by
    obtain ⟨hrow, hrowCompact, hrowSupport⟩ := isTest_partialD htest hcompact hsupport row
    rw [partialD_partialD_swap htest direction row]
    simpa only [partialD, smul_eq_mul, mul_comm] using
      (hderivative row (EuclideanSpace.single direction 1)).integral_eq hrow hrowCompact hrowSupport
  simp_rw [hparts] at htested
  rw [Finset.sum_neg_distrib] at htested
  linarith

theorem differentiated_weak_flux_vector_equation
    {dimension : ℕ} (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (flux : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : Fin dimension → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (hderivative : ∀ row, EllipticPdes.HasWeakFDerivOn region (flux row) (derivative row) volume)
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∑ row, ∫ point, flux row point * partialD row test point) =
        ∫ point, source point * test point)
    (direction : Fin dimension) :
    ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∫ point, inner ℝ
        ((WithLp.toLp 2 (fun row => derivative row point (EuclideanSpace.single direction 1)) :
          EuclideanSpace ℝ (Fin dimension)) + source point • EuclideanSpace.single direction 1)
        (gradient test point)) = 0 := by
  intro test htest hcompact hsupport
  have hscalar := differentiated_weak_flux_equation region flux derivative hderivative source hsource
    hweak direction test htest hcompact hsupport
  have hterm (row : Fin dimension) : Integrable
      (fun point => derivative row point (EuclideanSpace.single direction 1) * partialD row test point) := by
    obtain ⟨hrow, hrowCompact, hrowSupport⟩ := isTest_partialD htest hcompact hsupport row
    simpa only [smul_eq_mul, mul_comm] using
      (hderivative row (EuclideanSpace.single direction 1)).locallyIntegrableOn
        |>.integrable_smul_of_tsupport_subset hrow.continuous hrowCompact hrowSupport
  have hsourceTerm : Integrable (fun point => source point * partialD direction test point) := by
    obtain ⟨hpartial, hpartialCompact, hpartialSupport⟩ := isTest_partialD htest hcompact hsupport direction
    simpa only [smul_eq_mul, mul_comm] using
      hsource.integrable_smul_of_tsupport_subset hpartial.continuous hpartialCompact hpartialSupport
  have hpoint (point : EuclideanSpace ℝ (Fin dimension)) :
      inner ℝ
        ((WithLp.toLp 2 (fun row => derivative row point (EuclideanSpace.single direction 1)) :
          EuclideanSpace ℝ (Fin dimension)) + source point • EuclideanSpace.single direction 1)
        (gradient test point) =
      (∑ row, derivative row point (EuclideanSpace.single direction 1) * partialD row test point) +
        source point * partialD direction test point := by
    have hgradient (row : Fin dimension) : gradient test point row = partialD row test point := by
      simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, partialD] using
        EllipticPdes.inner_gradient_right test point (EuclideanSpace.single row 1)
    rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp only [PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply, map_one, one_mul, hgradient]
  simp_rw [hpoint]
  rw [integral_add (integrable_finsetSum _ (fun row _ => hterm row)) hsourceTerm,
    integral_finsetSum _ (fun row _ => hterm row)]
  exact hscalar

end

end JSPPenrose
