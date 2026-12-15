module

public import JSPPenrose.WeakFluxDifferentiation

/-!
The weak derivatives of a genuine weak gradient commute on an open
Euclidean domain. All fields remain their original representatives.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem weak_hessian_symmetry
    {dimension : ℕ} (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (function : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (first : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (second : Fin dimension → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (hfirst : EllipticPdes.HasWeakFDerivOn region function (gradCLM first) volume)
    (hsecond : ∀ row, EllipticPdes.HasWeakFDerivOn region (first row) (second row) volume)
    (row column : Fin dimension) :
    (fun point => second row point (EuclideanSpace.single column 1)) =ᵐ[volume.restrict region]
      fun point => second column point (EuclideanSpace.single row 1) := by
  apply EllipticPdes.ae_eq_of_forall_integral_smul_eq
    (hsecond row (EuclideanSpace.single column 1)).locallyIntegrableOn
    (hsecond column (EuclideanSpace.single row 1)).locallyIntegrableOn
  intro test htest hcompact hsupport
  obtain ⟨hrowTest, hrowCompact, hrowSupport⟩ := isTest_partialD htest hcompact hsupport row
  obtain ⟨hcolumnTest, hcolumnCompact, hcolumnSupport⟩ :=
    isTest_partialD htest hcompact hsupport column
  have hfirstRow := (hfirst (EuclideanSpace.single row 1)).integral_eq
    hcolumnTest hcolumnCompact hcolumnSupport
  have hfirstColumn := (hfirst (EuclideanSpace.single column 1)).integral_eq
    hrowTest hrowCompact hrowSupport
  have hsecondRow := (hsecond row (EuclideanSpace.single column 1)).integral_eq htest hcompact hsupport
  have hsecondColumn := (hsecond column (EuclideanSpace.single row 1)).integral_eq htest hcompact hsupport
  simp only [gradCLM_apply_single, smul_eq_mul] at hfirstRow hfirstColumn hsecondRow hsecondColumn ⊢
  change (∫ point, partialD row (partialD column test) point * function point) =
    -(∫ point, partialD column test point * first row point) at hfirstRow
  change (∫ point, partialD column (partialD row test) point * function point) =
    -(∫ point, partialD row test point * first column point) at hfirstColumn
  change (∫ point, partialD column test point * first row point) =
    -(∫ point, test point * second row point (EuclideanSpace.single column 1)) at hsecondRow
  change (∫ point, partialD row test point * first column point) =
    -(∫ point, test point * second column point (EuclideanSpace.single row 1)) at hsecondColumn
  rw [partialD_partialD_swap htest column row] at hfirstRow
  linarith

end

end JSPPenrose
