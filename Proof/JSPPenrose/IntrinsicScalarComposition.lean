module

public import JSPPenrose.LocalNormalizedScalarEquation

/-! The intrinsic scalar Hessian obeys the ordinary one-variable chain rule. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem mvfderiv_scalar_composition
    (function : M → ℝ) (outer : ℝ → ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (houter : DifferentiableAt ℝ outer (function point)) (vector : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (outer ∘ function) point vector =
      deriv outer (function point) * mvfderiv (I := 𝓡∂ 3) function point vector := by
  rw [mvfderiv_comp_apply point houter.mdifferentiableAt hfunction vector,
    mvfderiv_eq_fderiv]
  change fderiv ℝ outer (function point)
      (mvfderiv (I := 𝓡∂ 3) function point vector) = _
  exact fderiv_eq_deriv_mul

theorem gradient_scalar_composition (data : SmoothInitialData M)
    (function : M → ℝ) (outer : ℝ → ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (houter : DifferentiableAt ℝ outer (function point)) :
    data.gradient (outer ∘ function) point = deriv outer (function point) • data.gradient function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro vector
  change data.metric.inner point (data.gradient (outer ∘ function) point) vector =
    data.metric.inner point (deriv outer (function point) • data.gradient function point) vector
  simp only [data.gradient_pairing, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact mvfderiv_scalar_composition function outer hfunction houter vector

theorem hessian_scalar_composition (data : SmoothInitialData M)
    (function : M → ℝ) (outer : ℝ → ℝ) {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (houter : ContDiffAt ℝ 2 outer (function point))
    (direction vector : SpatialTangent point) :
    data.hessianTensor (outer ∘ function) point direction vector =
      deriv (deriv outer) (function point) *
        mvfderiv (I := 𝓡∂ 3) function point direction *
        mvfderiv (I := 𝓡∂ 3) function point vector +
      deriv outer (function point) * data.hessianTensor function point direction vector := by
  let field : SpatialVectorField M := extend SpatialPoint vector
  let directional : M → ℝ := fun other => mvfderiv (I := 𝓡∂ 3) function other (field other)
  have hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint vector
  have hcomposition : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (outer ∘ function) point :=
    houter.comp_contMDiffAt hfunction
  have hfunctionNear :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hfunction
  have houterNear := hfunction.continuousAt.eventually (houter.eventually (by norm_num))
  have hfirst : (fun other => mvfderiv (I := 𝓡∂ 3) (outer ∘ function) other (field other))
      =ᶠ[𝓝 point] (fun other => deriv outer (function other) * directional other) := by
    filter_upwards [hfunctionNear, houterNear] with other hfirst hsecond
    exact mvfderiv_scalar_composition function outer (hfirst.mdifferentiableAt (by norm_num))
      (hsecond.differentiableAt (by norm_num)) (field other)
  have hdirectional : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) directional point :=
    (hfunction.mvfderiv (hfield.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) (by norm_num)).mdifferentiableAt
      (by norm_num)
  have houterDerivative : DifferentiableAt ℝ (deriv outer) (function point) :=
    (houter.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hcoefficient : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (deriv outer ∘ function) point :=
    houterDerivative.mdifferentiableAt.comp point (hfunction.mdifferentiableAt (by norm_num))
  have hfieldDifferentiable := hfield.mdifferentiableAt (by simp)
  have hcompositionHessian := data.hessianTensor_apply_of_contMDiffAt_two hcomposition
    hfieldDifferentiable direction
  have hfunctionHessian := data.hessianTensor_apply_of_contMDiffAt_two hfunction
    hfieldDifferentiable direction
  have hproduct := mvfderiv_fun_mul hcoefficient hdirectional
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => deriv outer (function other) * directional other) point = _ at hproduct
  rw [mvfderiv_eq_of_eventuallyEq hfirst, hproduct] at hcompositionHessian
  simp only [add_apply, smul_apply, smul_eq_mul] at hcompositionHessian
  rw [mvfderiv_scalar_composition function (deriv outer)
      (hfunction.mdifferentiableAt (by norm_num)) houterDerivative direction,
    mvfderiv_scalar_composition function outer
      (hfunction.mdifferentiableAt (by norm_num)) (houter.differentiableAt (by norm_num))
      (data.connection field point direction)] at hcompositionHessian
  simp only [field, extend_apply_self] at hcompositionHessian hfunctionHessian
  dsimp only [directional, field] at hcompositionHessian
  rw [extend_apply_self] at hcompositionHessian
  rw [hcompositionHessian, hfunctionHessian]
  simp only [Function.comp_apply]
  ring

end

end JSPPenrose.SmoothInitialData
