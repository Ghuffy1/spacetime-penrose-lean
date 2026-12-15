module

public import JSPPenrose.ParameterCurveChain

/-!
The derivative of a smooth scalar along a manifold curve depends only
on the base point and tangent velocity. This transfers the already
computed level variation to the actual common collar curve.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hasDerivAt_scalar_on_curve (function : M → ℝ) (curve : ℝ → M) (time : ℝ)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (curve time))
    (velocity : SpatialTangent (curve time))
    (hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve time
      ((1 : ℝ →L[ℝ] ℝ).smulRight velocity)) :
    HasDerivAt (function ∘ curve)
      (mvfderiv (I := 𝓡∂ 3) function (curve time) velocity) time := by
  have hscalar := hfunction.comp time hcurve.mdifferentiableAt
  have hchain := mvfderiv_comp time hfunction hcurve.mdifferentiableAt
  rw [mvfderiv_eq_fderiv] at hchain
  have hvalue := congrArg (fun derivative : ℝ →L[ℝ] ℝ => derivative 1) hchain
  rw [hcurve.mfderiv] at hvalue
  have hvalue : fderiv ℝ (function ∘ curve) time 1 =
      mvfderiv (I := 𝓡∂ 3) function (curve time) velocity := by
    simpa +instances only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul] using! hvalue
  exact hscalar.differentiableAt.hasFDerivAt.hasDerivAt.congr_deriv hvalue

theorem hasDerivAt_transfer_same_velocity (function : M → ℝ)
    (first second : ℝ → M) (time : ℝ) (hbase : first time = second time)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (first time))
    (velocity : SpatialTangent (first time))
    (hfirst : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) first time
      ((1 : ℝ →L[ℝ] ℝ).smulRight velocity))
    (hsecond : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) second time
      ((1 : ℝ →L[ℝ] ℝ).smulRight velocity))
    {derivative : ℝ} (hknown : HasDerivAt (function ∘ first) derivative time) :
    HasDerivAt (function ∘ second) derivative time := by
  have hfirstFormula := hasDerivAt_scalar_on_curve function first time hfunction velocity hfirst
  have hsecondFunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (second time) := by
    rw [← hbase]
    exact hfunction
  have hsecondFormula := hasDerivAt_scalar_on_curve function second time hsecondFunction velocity hsecond
  have hvalue : mvfderiv (I := 𝓡∂ 3) function (second time) velocity = derivative := by
    rw [← hbase]
    exact hfirstFormula.unique hknown
  exact hsecondFormula.congr_deriv hvalue

end

end JSPPenrose
