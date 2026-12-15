module

public import JSPPenrose.FiniteHomogeneousNeumann
public import JSPPenrose.RegularizedNormDifference

/-!
Pointwise convergence of intrinsic first and second derivatives passes
the regularized scalar equation and the Neumann condition to a limit.
When the regularizer and forcing tend to zero, the limit satisfies the
homogeneous gradient equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

namespace RegularizedNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem value_tendsto {sequence : ℕ → V} {vector : V} {regularizer : ℕ → ℝ}
    {regularizerLimit : ℝ} (hvector : Tendsto sequence atTop (𝓝 vector))
    (hregularizer : Tendsto regularizer atTop (𝓝 regularizerLimit)) :
    Tendsto (fun index => value (regularizer index) (sequence index)) atTop
      (𝓝 (value regularizerLimit vector)) := by
  exact ((hvector.norm.pow 2).add (hregularizer.pow 2)).sqrt

omit [InnerProductSpace ℝ V] in
theorem value_tendsto_norm {sequence : ℕ → V} {vector : V} {regularizer : ℕ → ℝ}
    (hvector : Tendsto sequence atTop (𝓝 vector)) (hregularizer : Tendsto regularizer atTop (𝓝 0)) :
    Tendsto (fun index => value (regularizer index) (sequence index)) atTop (𝓝 ‖vector‖) := by
  have hzero : value 0 vector = ‖vector‖ := by
    simp only [value, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_norm]
  simpa only [hzero] using value_tendsto hvector hregularizer

end RegularizedNorm

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_tendsto_of_differential_tendsto (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ) (point : M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) :
    Tendsto (fun index => data.gradient (sequence index) point) atTop (𝓝 (data.gradient limit point)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm.continuous.continuousAt.tendsto.comp
    hderivative

theorem laplacian_tendsto_of_hessian_tendsto (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ) (point : M)
    (hhessian : Tendsto (fun index => data.hessianTensor (sequence index) point) atTop
      (𝓝 (data.hessianTensor limit point))) :
    Tendsto (fun index => data.laplacian (sequence index) point) atTop (𝓝 (data.laplacian limit point)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact (MetricContraction.traceMap (V := SpatialTangent point)).continuous.continuousAt.tendsto.comp hhessian

theorem normalDerivative_tendsto (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ) (point : BoundaryPoint M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point.val))) :
    Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val
      (data.boundaryUnitNormal.value point)) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hcontinuous : Continuous (fun derivative : SpatialTangent point.val →L[ℝ] ℝ =>
      derivative (data.boundaryUnitNormal.value point)) := continuous_id.clm_apply continuous_const
  exact hcontinuous.continuousAt.tendsto.comp hderivative

theorem normalDerivative_eq_zero_of_limit (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ) (point : BoundaryPoint M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point.val)))
    (hneumann : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val
      (data.boundaryUnitNormal.value point)) atTop (𝓝 0)) :
    mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = 0 :=
  tendsto_nhds_unique (data.normalDerivative_tendsto sequence limit point hderivative) hneumann

theorem regularizedGradientNorm_tendsto_norm (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ) (regularizer : ℕ → M → ℝ) (point : M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hregularizer : Tendsto (fun index => regularizer index point) atTop (𝓝 0)) :
    Tendsto (fun index => data.regularizedGradientNorm (sequence index) (regularizer index) point)
      atTop (𝓝 (data.tangentNorm point (data.gradient limit point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have h := RegularizedNorm.value_tendsto_norm
    (data.gradient_tendsto_of_differential_tendsto sequence limit point hderivative) hregularizer
  simpa only [regularizedGradientNorm, RegularizedNorm.value, data.tangentNorm_eq_bundle_norm] using h

theorem homogeneous_gradient_equation_of_limit (data : SmoothInitialData M)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (coefficient regularizer forcing : ℕ → M → ℝ) (limitCoefficient : M → ℝ) (point : M)
    (hderivative : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hhessian : Tendsto (fun index => data.hessianTensor (sequence index) point) atTop
      (𝓝 (data.hessianTensor limit point)))
    (hcoefficient : Tendsto (fun index => coefficient index point) atTop (𝓝 (limitCoefficient point)))
    (hregularizer : Tendsto (fun index => regularizer index point) atTop (𝓝 0))
    (hforcing : Tendsto (fun index => forcing index point) atTop (𝓝 0))
    (hequation : ∀ᶠ index in atTop,
      -data.laplacian (sequence index) point = coefficient index point *
        data.regularizedGradientNorm (sequence index) (regularizer index) point + forcing index point) :
    -data.laplacian limit point =
      limitCoefficient point * data.tangentNorm point (data.gradient limit point) := by
  have hleft := (data.laplacian_tendsto_of_hessian_tendsto sequence limit point hhessian).neg
  have hright := (hcoefficient.mul
    (data.regularizedGradientNorm_tendsto_norm sequence limit regularizer point hderivative hregularizer)).add hforcing
  have hequal := tendsto_nhds_unique hleft
    (hright.congr' (hequation.mono fun _ hequal => hequal.symm))
  simpa only [add_zero] using hequal

end SmoothInitialData

end

end JSPPenrose
