module

public import JSPPenrose.ScalarEquationLimit

/-!
Limits of the regularized scalar equation retain arbitrary limiting
regularizer, forcing and prescribed normal derivative. The intrinsic
gradient and Hessian convergence hypotheses refer to the actual scalar
functions and the fixed initial metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem regularizedGradientNorm_tendsto (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (regularizer : ℕ → M → ℝ) (limitRegularizer : M → ℝ) (point : M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hregularizer : Tendsto (fun index => regularizer index point) atTop (𝓝 (limitRegularizer point))) :
    Tendsto (fun index => data.regularizedGradientNorm (sequence index) (regularizer index) point)
      atTop (𝓝 (data.regularizedGradientNorm limit limitRegularizer point)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have h := RegularizedNorm.value_tendsto
    (data.gradient_tendsto_of_differential_tendsto sequence limit point hderivative) hregularizer
  simpa only [regularizedGradientNorm, RegularizedNorm.value, data.tangentNorm_eq_bundle_norm] using h

theorem normalDerivative_eq_of_limit (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ) (point : BoundaryPoint M) (datum : ℝ)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point.val)))
    (hneumann : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val
      (data.boundaryUnitNormal.value point)) atTop (𝓝 datum)) :
    mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = datum :=
  tendsto_nhds_unique (data.normalDerivative_tendsto sequence limit point hderivative) hneumann

theorem regularizedLaplacianSource_tendsto (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (coefficient regularizer forcing : ℕ → M → ℝ)
    (limitCoefficient limitRegularizer limitForcing : M → ℝ) (point : M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hcoefficient : Tendsto (fun index => coefficient index point) atTop (𝓝 (limitCoefficient point)))
    (hregularizer : Tendsto (fun index => regularizer index point) atTop (𝓝 (limitRegularizer point)))
    (hforcing : Tendsto (fun index => forcing index point) atTop (𝓝 (limitForcing point))) :
    Tendsto (fun index => data.regularizedLaplacianSource (sequence index)
        (coefficient index) (regularizer index) (forcing index) point) atTop
      (𝓝 (data.regularizedLaplacianSource limit limitCoefficient limitRegularizer limitForcing point)) := by
  exact (hcoefficient.mul (data.regularizedGradientNorm_tendsto sequence limit regularizer
    limitRegularizer point hderivative hregularizer)).add hforcing

theorem regularized_equation_of_limit (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (coefficient regularizer forcing : ℕ → M → ℝ)
    (limitCoefficient limitRegularizer limitForcing : M → ℝ) (point : M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hhessian : Tendsto (fun index => data.hessianTensor (sequence index) point) atTop
      (𝓝 (data.hessianTensor limit point)))
    (hcoefficient : Tendsto (fun index => coefficient index point) atTop (𝓝 (limitCoefficient point)))
    (hregularizer : Tendsto (fun index => regularizer index point) atTop (𝓝 (limitRegularizer point)))
    (hforcing : Tendsto (fun index => forcing index point) atTop (𝓝 (limitForcing point)))
    (hequation : ∀ᶠ index in atTop,
      -data.laplacian (sequence index) point = data.regularizedLaplacianSource (sequence index)
        (coefficient index) (regularizer index) (forcing index) point) :
    -data.laplacian limit point =
      data.regularizedLaplacianSource limit limitCoefficient limitRegularizer limitForcing point := by
  have hleft := (data.laplacian_tendsto_of_hessian_tendsto sequence limit point hhessian).neg
  have hright := data.regularizedLaplacianSource_tendsto sequence limit coefficient regularizer
    forcing limitCoefficient limitRegularizer limitForcing point hderivative hcoefficient hregularizer hforcing
  exact tendsto_nhds_unique hleft (hright.congr' (hequation.mono fun _ hequal => hequal.symm))

end

end JSPPenrose.SmoothInitialData
