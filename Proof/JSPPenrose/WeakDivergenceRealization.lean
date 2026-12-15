module

public import EllipticPdes.Embedding.WeakGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A vector flux with genuine weak first derivatives has its strong
divergence as a locally integrable scalar. The variational identity
identifies that scalar almost everywhere, including the source sign.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem strong_divergence_of_weak_flux
    {dimension : ℕ} (region : Opens (EuclideanSpace ℝ (Fin dimension)))
    (flux : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : Fin dimension → EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ)
    (hderivative : ∀ index, EllipticPdes.HasWeakFDerivOn region (flux index) (derivative index) volume)
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hsource : LocallyIntegrableOn source region volume)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
      (∑ index, ∫ point, flux index point * partialD index test point) =
        ∫ point, source point * test point) :
    (fun point => ∑ index, derivative index point (EuclideanSpace.single index 1))
      =ᵐ[volume.restrict region] fun point => -source point := by
  classical
  have hsum : LocallyIntegrableOn
      (fun point => ∑ index, derivative index point (EuclideanSpace.single index 1)) region volume := by
    apply (locallyIntegrableOn_iff region.isOpen.isLocallyClosed).mpr
    intro compact hcompactRegion hcompact
    exact integrable_finsetSum _ (fun index _ =>
      (hderivative index (EuclideanSpace.single index 1)).locallyIntegrableOn
        |>.integrableOn_compact_subset hcompactRegion hcompact)
  apply EllipticPdes.ae_eq_of_forall_integral_smul_eq hsum hsource.neg
  intro test htest hcompact hsupport
  have hterm (index : Fin dimension) : Integrable
      (fun point => test point * derivative index point (EuclideanSpace.single index 1)) volume := by
    simpa only [smul_eq_mul] using
      (hderivative index (EuclideanSpace.single index 1)).locallyIntegrableOn
        |>.integrable_smul_of_tsupport_subset htest.continuous hcompact hsupport
  have hparts (index : Fin dimension) :
      (∫ point, flux index point * partialD index test point) =
        -(∫ point, test point * derivative index point (EuclideanSpace.single index 1)) := by
    simpa only [partialD, smul_eq_mul, mul_comm] using
      (hderivative index (EuclideanSpace.single index 1)).integral_eq htest hcompact hsupport
  have hequation := hweak test htest hcompact hsupport
  simp_rw [hparts] at hequation
  rw [Finset.sum_neg_distrib] at hequation
  have hintegral : (∫ point, test point *
      (∑ index, derivative index point (EuclideanSpace.single index 1))) =
      ∑ index, ∫ point, test point * derivative index point (EuclideanSpace.single index 1) := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ (fun index _ => hterm index)
  simp only [smul_eq_mul]
  rw [hintegral]
  have hnegative : (∫ point, test point * -source point) =
      -(∫ point, source point * test point) := by
    have hfunctions : (fun point => test point * -source point) =
        fun point => -(source point * test point) := by
      funext point
      ring
    rw [hfunctions, integral_neg]
  simp only [Pi.neg_apply]
  rw [hnegative]
  linarith

end

end JSPPenrose
