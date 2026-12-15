module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compactly supported C1 functions have simultaneous smooth value and derivative approximation. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff Convolution Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_smooth_value_derivative_approximation
    {function : E → F} (hfunction : ContDiff ℝ 1 function)
    (hsupport : HasCompactSupport function) {error : ℝ} (herror : 0 < error) :
    ∃ smooth : E → F, ContDiff ℝ ∞ smooth ∧
      (∀ point, ‖smooth point - function point‖ < error) ∧
      ∀ point, ‖fderiv ℝ smooth point - fderiv ℝ function point‖ < error := by
  let measure : Measure E := Measure.addHaar
  have hvalueUniform : UniformContinuous function :=
    hsupport.uniformContinuous_of_continuous hfunction.continuous
  have hderivativeContinuous : Continuous (fderiv ℝ function) :=
    hfunction.continuous_fderiv one_ne_zero
  have hderivativeUniform : UniformContinuous (fderiv ℝ function) :=
    (hsupport.fderiv ℝ).uniformContinuous_of_continuous hderivativeContinuous
  obtain ⟨valueRadius, hvalueRadius, hvalueClose⟩ :=
    Metric.uniformContinuous_iff.mp hvalueUniform (error / 2) (half_pos herror)
  obtain ⟨derivativeRadius, hderivativeRadius, hderivativeClose⟩ :=
    Metric.uniformContinuous_iff.mp hderivativeUniform (error / 2) (half_pos herror)
  let radius := min valueRadius derivativeRadius
  have hradius : 0 < radius := lt_min hvalueRadius hderivativeRadius
  let bump : ContDiffBump (0 : E) := ⟨radius / 2, radius, half_pos hradius, half_lt_self hradius⟩
  let smooth := (bump.normed measure ⋆[lsmul ℝ ℝ, measure] function)
  have hsmooth : ContDiff ℝ ∞ smooth :=
    bump.hasCompactSupport_normed.contDiff_convolution_left _ bump.contDiff_normed
      hfunction.continuous.locallyIntegrable
  have hderivative (point : E) : fderiv ℝ smooth point =
      (bump.normed measure ⋆[lsmul ℝ ℝ, measure] fderiv ℝ function) point := by
    have h := hsupport.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (μ := measure)
      (f := bump.normed measure) (bump.continuous_normed (μ := measure)).locallyIntegrable
      hfunction point
    rw [h.fderiv]
    apply ContinuousLinearMap.ext
    intro vector
    rw [convolution_precompR_apply (lsmul ℝ ℝ) (μ := measure) bump.continuous_normed.locallyIntegrable
      (hsupport.fderiv ℝ) hderivativeContinuous]
    have hintegrable : Integrable (fun other =>
        (bump.normed measure other) • fderiv ℝ function (point - other)) measure := by
      simpa only [ConvolutionExistsAt, lsmul_apply] using
        (hsupport.fderiv ℝ).convolutionExists_right (lsmul ℝ ℝ) (μ := measure)
          bump.continuous_normed.locallyIntegrable hderivativeContinuous point
    simpa only [convolution_def, lsmul_apply, ContinuousLinearMap.smul_apply] using
      (ContinuousLinearMap.integral_apply hintegrable vector).symm
  refine ⟨smooth, hsmooth, ?_, ?_⟩
  · intro point
    have hbound := bump.dist_normed_convolution_le (μ := measure)
      hfunction.continuous.aestronglyMeasurable (x₀ := point) (ε := error / 2) (by
        intro other hother
        exact (hvalueClose (lt_of_lt_of_le (mem_ball.mp hother) (min_le_left _ _))).le)
    have hhalf : ‖smooth point - function point‖ ≤ error / 2 := by
      simpa only [smooth, dist_eq_norm] using hbound
    exact hhalf.trans_lt (half_lt_self herror)
  · intro point
    rw [hderivative]
    have hbound := bump.dist_normed_convolution_le (μ := measure)
      hderivativeContinuous.aestronglyMeasurable (x₀ := point) (ε := error / 2) (by
        intro other hother
        exact (hderivativeClose (lt_of_lt_of_le (mem_ball.mp hother) (min_le_right _ _))).le)
    have hhalf : ‖(bump.normed measure ⋆[lsmul ℝ ℝ, measure] fderiv ℝ function) point -
        fderiv ℝ function point‖ ≤ error / 2 := by
      simpa only [dist_eq_norm] using hbound
    exact hhalf.trans_lt (half_lt_self herror)

end

end JSPPenrose
