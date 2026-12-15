module

public import JSPPenrose.AffineMeasureScaling
public import EllipticPdes.Embedding.GagliardoNirenberg

/-!
Weak gradients transform under positive affine dilations with the
actual scale factor. The proof changes variables in the original test
identity, using the exact Haar-measure pushforward.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {dimension : ℕ}

theorem positiveAffineEquiv_inverse (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) (point : EuclideanSpace ℝ (Fin dimension)) :
    (positiveAffineEquiv center hscale).symm point = scale⁻¹ • (point - center) := by
  change scale⁻¹ • (-center + point) = scale⁻¹ • (point - center)
  congr 1
  abel

theorem contDiff_positiveAffineEquiv (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) :
    ContDiff ℝ (⊤ : ℕ∞) (positiveAffineEquiv center hscale) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun point : EuclideanSpace ℝ (Fin dimension) => center + scale • point)
  have hscaled : ContDiff ℝ (⊤ : ℕ∞)
      (fun point : EuclideanSpace ℝ (Fin dimension) => scale • point) :=
    contDiff_id.const_smul scale
  exact contDiff_const.add hscaled

theorem contDiff_positiveAffineEquiv_inverse (center : EuclideanSpace ℝ (Fin dimension))
    {scale : ℝ} (hscale : 0 < scale) :
    ContDiff ℝ (⊤ : ℕ∞) (positiveAffineEquiv center hscale).symm := by
  have hinverse : ((positiveAffineEquiv center hscale).symm :
      EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)) =
        (fun point => scale⁻¹ • (point - center)) :=
    funext (positiveAffineEquiv_inverse center hscale)
  rw [hinverse]
  exact (show ContDiff ℝ (⊤ : ℕ∞)
    (fun point : EuclideanSpace ℝ (Fin dimension) => point - center) from
      contDiff_id.sub contDiff_const).const_smul scale⁻¹

theorem partialD_comp_positiveAffine_inverse
    (center : EuclideanSpace ℝ (Fin dimension)) {scale : ℝ} (hscale : 0 < scale)
    (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
    (index : Fin dimension) (point : EuclideanSpace ℝ (Fin dimension)) :
    partialD index (test ∘ (positiveAffineEquiv center hscale).symm) point =
      scale⁻¹ * partialD index test ((positiveAffineEquiv center hscale).symm point) := by
  have hinverse : HasFDerivAt (positiveAffineEquiv center hscale).symm
      (scale⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dimension))) point := by
    rw [show (positiveAffineEquiv center hscale).symm =
      (fun other => scale⁻¹ • (other - center)) from funext (positiveAffineEquiv_inverse center hscale)]
    exact ((hasFDerivAt_id point).sub_const center).const_smul scale⁻¹
  have hcomposition := ((htest.differentiable (by simp) _).hasFDerivAt.comp point hinverse).fderiv
  change fderiv ℝ (test ∘ (positiveAffineEquiv center hscale).symm) point
      (EuclideanSpace.single index 1) = _
  rw [hcomposition]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, partialD]

theorem setIntegral_comp_positiveAffineEquiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : EuclideanSpace ℝ (Fin dimension)) {scale : ℝ} (hscale : 0 < scale)
    (region : Set (EuclideanSpace ℝ (Fin dimension))) (function : EuclideanSpace ℝ (Fin dimension) → F) :
    (∫ point in region, function (positiveAffineEquiv center hscale point)) =
      (scale ^ dimension)⁻¹ •
        ∫ point in positiveAffineEquiv center hscale '' region, function point := by
  rw [← integral_map_equiv (positiveAffineEquiv center hscale) function,
    map_restrict_positiveAffineEquiv, integral_smul_measure]
  simp only [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (pow_nonneg hscale.le _))]

theorem hasWeakGradOn_comp_positiveAffine
    (center : EuclideanSpace ℝ (Fin dimension)) {scale : ℝ} (hscale : 0 < scale)
    (region : Set (EuclideanSpace ℝ (Fin dimension)))
    {value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {derivative : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hweak : HasWeakGradOn (positiveAffineEquiv center hscale '' region) value derivative) :
    HasWeakGradOn region (value ∘ positiveAffineEquiv center hscale)
      (fun index point => scale * derivative index (positiveAffineEquiv center hscale point)) := by
  intro test hsmooth hcompact hsupport index
  let transform := positiveAffineEquiv center hscale
  let transformHomeomorph := (Homeomorph.smul (Units.mk0 scale hscale.ne')).trans
    (Homeomorph.addLeft center)
  let transformedTest := test ∘ transform.symm
  have htestSmooth : ContDiff ℝ (⊤ : ℕ∞) transformedTest :=
    hsmooth.comp (contDiff_positiveAffineEquiv_inverse center hscale)
  have htestCompact : HasCompactSupport transformedTest :=
    hcompact.comp_homeomorph transformHomeomorph.symm
  have htestSupport : tsupport transformedTest ⊆ transform '' region := by
    change tsupport (test ∘ transformHomeomorph.symm) ⊆ transform '' region
    rw [tsupport_comp_homeomorph]
    intro point hpoint
    exact ⟨transform.symm point, hsupport hpoint, transform.apply_symm_apply point⟩
  have htestDerivative := partialD_comp_positiveAffine_inverse center hscale test hsmooth index
  have horiginal := hweak transformedTest htestSmooth htestCompact htestSupport index
  have hleft : (∫ point in region, value (transform point) * partialD index test point) =
      (scale ^ dimension)⁻¹ * scale *
        ∫ point in transform '' region, value point * partialD index transformedTest point := by
    have hintegrand : (fun point => value (transform point) * partialD index test point) =
        (fun point => scale * (value point * partialD index transformedTest point)) ∘ transform := by
      funext point
      dsimp only [Function.comp_apply, transformedTest]
      rw [htestDerivative, transform.symm_apply_apply]
      field_simp [hscale.ne']
    rw [hintegrand]
    simpa only [transform, Function.comp_def, integral_const_mul, smul_eq_mul, mul_assoc] using
      (setIntegral_comp_positiveAffineEquiv (F := ℝ) center hscale region
        (fun point => scale * (value point * partialD index transformedTest point)))
  have hright : (∫ point in region, scale * derivative index (transform point) * test point) =
      (scale ^ dimension)⁻¹ * scale *
        ∫ point in transform '' region, derivative index point * transformedTest point := by
    have hintegrand : (fun point => scale * derivative index (transform point) * test point) =
        (fun point => scale * (derivative index point * transformedTest point)) ∘ transform := by
      funext point
      simp only [Function.comp_apply, transformedTest, transform.symm_apply_apply]
      ring
    rw [hintegrand]
    simpa only [transform, Function.comp_def, integral_const_mul, smul_eq_mul, mul_assoc] using
      (setIntegral_comp_positiveAffineEquiv (F := ℝ) center hscale region
        (fun point => scale * (derivative index point * transformedTest point)))
  change (∫ point in region, value (transform point) * partialD index test point) =
    -(∫ point in region, scale * derivative index (transform point) * test point)
  rw [hleft, hright, horiginal]
  ring

end

end JSPPenrose
