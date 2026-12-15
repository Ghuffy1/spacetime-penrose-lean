module

public import JSPPenrose.HausdorffVolume
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
The change-of-variables theorem between equally dimensional inner product spaces,
expressed using the metric norm determinant. The codomain can therefore be a
fixed Riemannian tangent space with its actual metric norm.
-/

@[expose] public section

namespace JSPPenrose.GeometricMeasure

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F] in
/-- The norm determinant varies continuously with a continuously differentiable map. -/
theorem continuousAt_normDet_fderiv {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (fun y => (fderiv ℝ f y).toLinearMap.normDet) x := by
  let b := stdOrthonormalBasis ℝ E
  have hderiv := hf.continuousAt_fderiv (by norm_num)
  have hgram : ContinuousAt (fun y => Matrix.gram ℝ (fun i => fderiv ℝ f y (b i))) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hderiv.clm_apply continuousAt_const).inner (hderiv.clm_apply continuousAt_const)
  have hroot := Real.continuous_sqrt.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp hgram)
  convert hroot using 1
  ext y
  change (fderiv ℝ f y).toLinearMap.normDet =
    Real.sqrt (Matrix.gram ℝ (fun i => (fderiv ℝ f y).toLinearMap (b i))).det
  rw [← (fderiv ℝ f y).toLinearMap.normDet_sq_eq_det_gram b]
  exact (Real.sqrt_sq (fderiv ℝ f y).toLinearMap.normDet_nonneg).symm

/-- The Euclidean Jacobian theorem is invariant under the choice of metric coordinates. -/
theorem lintegral_normDet_eq_volume_image {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet) =
      ofDimension (Module.finrank ℝ E) F (f '' s) := by
  let J : F ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ E) (finCongr hdim.symm)
  let g : E → E := J ∘ f
  let g' : E → E →L[ℝ] E := fun x => J.toContinuousLinearMap.comp (f' x)
  have hg' : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x := by
    intro x hx
    exact J.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x (hf' x hx)
  have hg : InjOn g s := J.injective.comp_injOn hf
  have hdet (x : E) : |(g' x).det| = (f' x).toLinearMap.normDet := by
    have hJ : J.toLinearMap.normDet = 1 := J.toLinearIsometry.normDet_eq_one
    rw [← LinearMap.normDet_eq_abs_det]
    change (J.toLinearMap.comp (f' x).toLinearMap).normDet = _
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim, hJ, one_mul]
  have hchange := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure E) hs hg' hg
  simp_rw [hdet] at hchange
  have hvolume : (volume : Measure E) (g '' s) =
      ofDimension (Module.finrank ℝ E) F (f '' s) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    change Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) ((J ∘ f) '' s) = _
    rw [show (J ∘ f) '' s = J '' (f '' s) from (image_image J f s).symm]
    exact J.isometry.euclideanHausdorffMeasure_image _
  exact hchange.trans hvolume

end

end JSPPenrose.GeometricMeasure
