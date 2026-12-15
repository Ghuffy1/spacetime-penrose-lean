module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace JSPPenrose

noncomputable section

open ContinuousLinearMap MeasureTheory Metric Set
open scoped ContDiff Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem fderiv_normed_convolution
    (measure : Measure E) [Measure.IsAddHaarMeasure measure] (bump : ContDiffBump (0 : E))
    {function : E → F} (hfunction : ContDiff ℝ 1 function) (hcompact : HasCompactSupport function) :
    fderiv ℝ (bump.normed measure ⋆[lsmul ℝ ℝ, measure] function) =
      bump.normed measure ⋆[lsmul ℝ ℝ, measure] fderiv ℝ function := by
  funext point
  have hkernel : LocallyIntegrable (bump.normed measure) measure :=
    (bump.continuous_normed (μ := measure)).locallyIntegrable
  have hderivative := hfunction.continuous_fderiv one_ne_zero
  have h := hcompact.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (μ := measure)
    (f := bump.normed measure) hkernel hfunction point
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro vector
  rw [convolution_precompR_apply (lsmul ℝ ℝ) (μ := measure) hkernel
    (hcompact.fderiv ℝ) hderivative]
  have hintegrable : Integrable (fun other =>
      (bump.normed measure other) • fderiv ℝ function (point - other)) measure := by
    simpa only [ConvolutionExistsAt, lsmul_apply] using
      (hcompact.fderiv ℝ).convolutionExists_right (lsmul ℝ ℝ) (μ := measure)
        hkernel hderivative point
  simpa only [convolution_def, lsmul_apply, smul_apply] using
    (ContinuousLinearMap.integral_apply hintegrable vector).symm

private theorem normed_convolution_error
    (measure : Measure E) [Measure.IsAddHaarMeasure measure] (bump : ContDiffBump (0 : E))
    (function : E → F) (hfunction : Continuous function) {radius error : ℝ}
    (hradius : bump.rOut ≤ radius) (herror : 0 < error)
    (hclose : ∀ first second, dist first second < radius → dist (function first) (function second) < error / 2) :
    ∀ point, ‖(bump.normed measure ⋆[lsmul ℝ ℝ, measure] function) point - function point‖ < error := by
  intro point
  have h := bump.dist_normed_convolution_le (μ := measure) hfunction.aestronglyMeasurable
    (x₀ := point) (ε := error / 2) (fun other hother =>
      (hclose other point (lt_of_lt_of_le (mem_ball.mp hother) hradius)).le)
  exact (by simpa only [dist_eq_norm] using h :
    ‖(bump.normed measure ⋆[lsmul ℝ ℝ, measure] function) point - function point‖ ≤ error / 2).trans_lt
    (half_lt_self herror)

/-- A single convolution approximates a compactly supported \(C^2\) function
and both of its Fréchet derivatives uniformly by a smooth function. -/
theorem exists_smooth_value_derivative_hessian_approximation
    {function : E → F} (hfunction : ContDiff ℝ 2 function)
    (hcompact : HasCompactSupport function) {error : ℝ} (herror : 0 < error) :
    ∃ smooth : E → F, ContDiff ℝ ∞ smooth ∧ HasCompactSupport smooth ∧
      (∀ point, ‖smooth point - function point‖ < error) ∧
      (∀ point, ‖fderiv ℝ smooth point - fderiv ℝ function point‖ < error) ∧
      ∀ point, ‖fderiv ℝ (fderiv ℝ smooth) point - fderiv ℝ (fderiv ℝ function) point‖ < error := by
  let measure : Measure E := Measure.addHaar
  have hfirst : ContDiff ℝ 1 (fderiv ℝ function) := hfunction.fderiv_right (by norm_num)
  have hfirstCompact := hcompact.fderiv ℝ
  have hsecondContinuous := hfirst.continuous_fderiv one_ne_zero
  have hvalueUniform := hcompact.uniformContinuous_of_continuous hfunction.continuous
  have hfirstUniform := hfirstCompact.uniformContinuous_of_continuous hfirst.continuous
  have hsecondUniform := (hfirstCompact.fderiv ℝ).uniformContinuous_of_continuous hsecondContinuous
  obtain ⟨valueRadius, hvalueRadius, hvalueClose⟩ :=
    Metric.uniformContinuous_iff.mp hvalueUniform (error / 2) (half_pos herror)
  obtain ⟨firstRadius, hfirstRadius, hfirstClose⟩ :=
    Metric.uniformContinuous_iff.mp hfirstUniform (error / 2) (half_pos herror)
  obtain ⟨secondRadius, hsecondRadius, hsecondClose⟩ :=
    (Metric.uniformContinuous_iff (f := fderiv ℝ (fderiv ℝ function))).mp
      hsecondUniform (error / 2) (half_pos herror)
  let radius := min valueRadius (min firstRadius secondRadius)
  have hradius : 0 < radius := lt_min hvalueRadius (lt_min hfirstRadius hsecondRadius)
  let bump : ContDiffBump (0 : E) := ⟨radius / 2, radius, half_pos hradius, half_lt_self hradius⟩
  let smooth := bump.normed measure ⋆[lsmul ℝ ℝ, measure] function
  have hsmooth : ContDiff ℝ ∞ smooth :=
    bump.hasCompactSupport_normed.contDiff_convolution_left _ bump.contDiff_normed
      hfunction.continuous.locallyIntegrable
  have hsmoothCompact : HasCompactSupport smooth :=
    bump.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hcompact
  have hfirstFormula : fderiv ℝ smooth = bump.normed measure ⋆[lsmul ℝ ℝ, measure] fderiv ℝ function :=
    fderiv_normed_convolution measure bump (hfunction.of_le (by norm_num)) hcompact
  have hsecondFormula :=
    fderiv_normed_convolution (F := E →L[ℝ] F) measure bump hfirst hfirstCompact
  refine ⟨smooth, hsmooth, hsmoothCompact, ?_, ?_, ?_⟩
  · exact normed_convolution_error measure bump function hfunction.continuous
      (min_le_left _ _) herror (fun _ _ h => hvalueClose h)
  · rw [hfirstFormula]
    exact normed_convolution_error measure bump (fderiv ℝ function) hfirst.continuous
      ((min_le_right _ _).trans (min_le_left _ _)) herror (fun _ _ h => hfirstClose h)
  · rw [hfirstFormula, hsecondFormula]
    exact normed_convolution_error measure bump (fderiv ℝ (fderiv ℝ function)) hsecondContinuous
      ((min_le_right _ _).trans (min_le_right _ _)) herror (fun _ _ h => hsecondClose h)

end

end JSPPenrose

#print axioms JSPPenrose.exists_smooth_value_derivative_hessian_approximation
