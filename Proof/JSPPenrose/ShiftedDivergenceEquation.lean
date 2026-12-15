module

public import JSPPenrose.BoundedSourceAverage
public import JSPPenrose.NonlinearEvansEnergy

/-!
Translation of a genuine local divergence equation produces another
divergence equation. The scalar source contributes its bounded segment
average with the sign determined by integration by parts.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

private theorem smooth_test_gradient_translate {dimension : ℕ}
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test)
    (shift point : EuclideanSpace ℝ (Fin dimension)) :
    gradient (fun other => test (other - shift)) point = gradient test (point - shift) := by
  have hderivative : HasFDerivAt (fun other => test (other - shift))
      (fderiv ℝ test (point - shift)) point := by
    simpa +instances only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using!
      (htest.differentiable (by simp) (point - shift)).hasFDerivAt.comp point
        ((hasFDerivAt_id point).sub_const shift)
  simp only [gradient, hderivative.fderiv]

theorem shifted_divergence_equation
    {dimension : ℕ} {domain innerRegion : Set (EuclideanSpace ℝ (Fin dimension))}
    (hinner : innerRegion ⊆ domain)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 volume)
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ) (hsource : Measurable source)
    (sourceBound : ℝ) (hsourceBound : ∀ point, |source point| ≤ sourceBound)
    (direction : Fin dimension) (step : ℝ) (hstep : step ≠ 0)
    (hshiftInside : ∀ point ∈ innerRegion, point + hshift direction step ∈ domain)
    (hweak : ∀ test : EuclideanSpace ℝ (Fin dimension) → ℝ, IsTestFn domain test →
      (∫ point, inner ℝ (flux point) (gradient test point)) = ∫ point, source point * test point)
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ} (htest : IsTestFn innerRegion test) :
    (∫ point, inner ℝ
      (step⁻¹ • (flux (point + hshift direction step) - flux point) +
        segmentSourceAverage source direction step point • EuclideanSpace.single direction 1)
      (gradient test point)) = 0 := by
  let displacement := hshift direction step
  let shiftedTest := fun point => test (point - displacement)
  have hshiftedSmooth : ContDiff ℝ (⊤ : ℕ∞) shiftedTest :=
    htest.contDiff.comp (contDiff_id.sub contDiff_const)
  have hshiftedCompact : HasCompactSupport shiftedTest := by
    simpa only [shiftedTest, Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
      htest.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-displacement))
  have hshiftedSupport : tsupport shiftedTest ⊆ domain := by
    rw [show shiftedTest = test ∘ Homeomorph.addRight (-displacement) from rfl,
      tsupport_comp_eq_preimage]
    intro point hpoint
    have horiginal : point - displacement ∈ innerRegion := by
      apply htest.tsupport_subset
      simpa only [Set.mem_preimage, Homeomorph.coe_addRight, sub_eq_add_neg] using hpoint
    have h := hshiftInside (point - displacement) horiginal
    simpa only [displacement, sub_add_cancel] using h
  have hshiftedTest : IsTestFn domain shiftedTest :=
    ⟨hshiftedSmooth, hshiftedCompact, hshiftedSupport⟩
  have hfirst := hweak shiftedTest hshiftedTest
  have hsecond := hweak test (htest.mono hinner)
  have htranslation : (∫ point, inner ℝ (flux (point + displacement)) (gradient test point)) =
      ∫ point, inner ℝ (flux point) (gradient shiftedTest point) := by
    have h := (measurePreserving_add_right volume displacement).integral_comp
      (measurableEmbedding_addRight displacement)
      (fun point => inner ℝ (flux point) (gradient test (point - displacement)))
    simpa only [shiftedTest, add_sub_cancel_right, smooth_test_gradient_translate htest.contDiff] using h
  have hsourceTranslation : (∫ point, source (point + displacement) * test point) =
      ∫ point, source point * shiftedTest point := by
    have h := (measurePreserving_add_right volume displacement).integral_comp
      (measurableEmbedding_addRight displacement) (fun point => source point * test (point - displacement))
    simpa only [add_sub_cancel_right, shiftedTest] using h
  have htranslated : (∫ point, inner ℝ (flux (point + displacement)) (gradient test point)) =
      ∫ point, source (point + displacement) * test point :=
    htranslation.trans (hfirst.trans hsourceTranslation.symm)
  have hgradientContinuous : Continuous (gradient test) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm.continuous.comp
      (htest.contDiff.continuous_fderiv (by simp))
  have hgradientCompact : HasCompactSupport (gradient test) :=
    (htest.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm) (map_zero _)
  have hgradientMem : MemLp (gradient test) 2 volume :=
    hgradientContinuous.memLp_of_hasCompactSupport hgradientCompact
  have hfluxShift : MemLp (fun point => flux (point + displacement)) 2 volume :=
    (Lp.memLp flux).comp_measurePreserving (measurePreserving_add_right volume displacement)
  have hpairFirst : Integrable (fun point => inner ℝ (flux (point + displacement)) (gradient test point)) volume :=
    ((hfluxShift.norm.integrable_mul hgradientMem.norm)).mono'
      (hfluxShift.aestronglyMeasurable.inner hgradientMem.aestronglyMeasurable)
      (Eventually.of_forall fun point => norm_inner_le_norm _ _)
  have hpairSecond : Integrable (fun point => inner ℝ (flux point) (gradient test point)) volume :=
    (((Lp.memLp flux).norm.integrable_mul hgradientMem.norm)).mono'
      ((Lp.memLp flux).aestronglyMeasurable.inner hgradientMem.aestronglyMeasurable)
      (Eventually.of_forall fun point => norm_inner_le_norm _ _)
  have hsourceFirst : Integrable (fun point => source (point + displacement) * test point) volume :=
    (htest.continuous.integrable_of_hasCompactSupport htest.hasCompactSupport).bdd_mul
      (hsource.comp (measurable_add_const displacement)).aestronglyMeasurable
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hsourceBound _)
  have hsourceSecond : Integrable (fun point => source point * test point) volume :=
    (htest.continuous.integrable_of_hasCompactSupport htest.hasCompactSupport).bdd_mul
      hsource.aestronglyMeasurable
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hsourceBound _)
  have hsourceAlgebra : (fun point => ((source (point + displacement) - source point) / step) * test point) =
      fun point => step⁻¹ * (source (point + displacement) * test point - source point * test point) := by
    funext point
    ring
  have hquotient : (∫ point, inner ℝ (step⁻¹ •
      (flux (point + displacement) - flux point)) (gradient test point)) =
      ∫ point, ((source (point + displacement) - source point) / step) * test point := by
    simp_rw [real_inner_smul_left, inner_sub_left]
    rw [integral_const_mul, integral_sub hpairFirst hpairSecond, htranslated, hsecond,
      hsourceAlgebra, integral_const_mul, integral_sub hsourceFirst hsourceSecond]
  have hsourceIdentity := bounded_source_difference_divergence hsource hsourceBound
    htest.contDiff htest.hasCompactSupport direction hstep
  have havgContinuous : AEStronglyMeasurable (segmentSourceAverage source direction step) volume :=
    (segmentSourceAverage_measurable hsource direction step).aestronglyMeasurable
  have hpartialInt : Integrable (fun point => segmentSourceAverage source direction step point *
      partialD direction test point) volume :=
    ((htest.continuous_partialD direction).integrable_of_hasCompactSupport
      (htest.hasCompactSupport_partialD direction)).bdd_mul havgContinuous
      (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using segmentSourceAverage_abs_le hsourceBound direction step point)
  have hpartial (point : EuclideanSpace ℝ (Fin dimension)) :
      inner ℝ (segmentSourceAverage source direction step point • EuclideanSpace.single direction 1)
        (gradient test point) = segmentSourceAverage source direction step point * partialD direction test point := by
    simp only [EllipticPdes.inner_gradient_right, partialD, map_smul, smul_eq_mul]
  have hquotientInt : Integrable (fun point => inner ℝ (step⁻¹ •
      (flux (point + displacement) - flux point)) (gradient test point)) volume := by
    simpa +instances only [real_inner_smul_left, inner_sub_left, Pi.sub_apply] using!
      (hpairFirst.sub hpairSecond).const_mul step⁻¹
  simp_rw [inner_add_left, hpartial]
  rw [integral_add hquotientInt hpartialInt, hquotient]
  change (∫ point, ((source (point + hshift direction step) - source point) / step) * test point) + _ = 0
  rw [hsourceIdentity]
  ring

end

end JSPPenrose
