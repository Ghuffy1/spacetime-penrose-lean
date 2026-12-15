module

public import JSPPenrose.ScalarEquationLimit

/-!
Scaling a regularized scalar solution scales its regularizer, forcing
and Neumann data. If the scale tends to zero and the first two intrinsic
derivatives converge, the limiting equation is homogeneous.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace RegularizedNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem value_smul (scalar : ℝ) (hnonnegative : 0 ≤ scalar) (regularizer : ℝ) (vector : V) :
    value (scalar * regularizer) (scalar • vector) = scalar * value regularizer vector := by
  unfold value
  rw [norm_smul, Real.norm_of_nonneg hnonnegative]
  have hsquare : (scalar * ‖vector‖) ^ 2 + (scalar * regularizer) ^ 2 =
      scalar ^ 2 * (‖vector‖ ^ 2 + regularizer ^ 2) := by ring
  rw [hsquare, Real.sqrt_mul (sq_nonneg scalar), Real.sqrt_sq_eq_abs, abs_of_nonneg hnonnegative]

end RegularizedNorm

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem regularizedGradientNorm_scale (data : SmoothInitialData M)
    (function regularizer : M → ℝ) (scalar : ℝ) (hnonnegative : 0 ≤ scalar) (point : M)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.regularizedGradientNorm (fun other => scalar * function other)
        (fun other => scalar * regularizer other) point =
      scalar * data.regularizedGradientNorm function regularizer point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgradient : data.gradient (fun other => scalar * function other) point =
      scalar • data.gradient function point := by
    simpa only [zero_add] using data.gradient_affine hdifferentiable 0 scalar
  simpa only [regularizedGradientNorm, hgradient, data.tangentNorm_eq_bundle_norm, RegularizedNorm.value] using
    RegularizedNorm.value_smul scalar hnonnegative (regularizer point) (data.gradient function point)

theorem scaled_regularized_equation (data : SmoothInitialData M)
    (function coefficient regularizer forcing : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (scalar : ℝ) (hnonnegative : 0 ≤ scalar) (point : M)
    (hequation : -data.laplacian function point = coefficient point *
      data.regularizedGradientNorm function regularizer point + forcing point) :
    -data.laplacian (fun other => scalar * function other) point = coefficient point *
      data.regularizedGradientNorm (fun other => scalar * function other)
        (fun other => scalar * regularizer other) point + scalar * forcing point := by
  have hlap : data.laplacian (fun other => scalar * function other) point =
      scalar * data.laplacian function point := by
    simpa only [zero_add] using data.laplacian_affine_two function hsmooth 0 scalar point
  rw [hlap, data.regularizedGradientNorm_scale function regularizer scalar hnonnegative point
    (hsmooth.mdifferentiableAt (by norm_num))]
  nlinarith [hequation]

theorem scaled_neumann_derivative (data : SmoothInitialData M)
    (function : M → ℝ) (scalar : ℝ) (point : BoundaryPoint M)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) :
    mvfderiv (I := 𝓡∂ 3) (fun other => scalar * function other) point.val
      (data.boundaryUnitNormal.value point) = -scalar := by
  have hderivative := affine_mvfderiv hdifferentiable 0 scalar
  simp only [zero_add] at hderivative
  rw [hderivative, smul_apply, smul_eq_mul, hneumann, mul_neg_one]

theorem zero_of_normalized_regularized_limit [PreconnectedSpace M] [NoncompactSpace M]
    (data : SmoothInitialData M) (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (coefficient regularizer forcing : M → ℝ) (hcoefficient : Continuous coefficient)
    (hderivative : ∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hhessian : ∀ point ∈ (𝓡∂ 3).interior M,
      Tendsto (fun index => data.hessianTensor (sequence index) point) atTop
        (𝓝 (data.hessianTensor limit point)))
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M, ∀ᶠ index in atTop,
      -data.laplacian (sequence index) point = coefficient point *
        data.regularizedGradientNorm (sequence index) (fun other => scale index * regularizer other) point +
          scale index * forcing point)
    (hneumann : ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (hlimit : Tendsto limit (cocompact M) (𝓝 0)) :
    ∀ point, limit point = 0 := by
  have hregularizer (point : M) : Tendsto (fun index => scale index * regularizer point) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul_const (regularizer point)
  have hforcing (point : M) : Tendsto (fun index => scale index * forcing point) atTop (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul_const (forcing point)
  apply data.zero_of_homogeneous_gradient_neumann_tendsto_two
    limit hsmooth coefficient hcoefficient ?_ ?_ hlimit
  · intro point hpoint
    exact data.homogeneous_gradient_equation_of_limit sequence limit (fun _ => coefficient)
      (fun index other => scale index * regularizer other) (fun index other => scale index * forcing other)
      coefficient point (hderivative point) (hhessian point hpoint) tendsto_const_nhds
      (hregularizer point) (hforcing point) (hequation point hpoint)
  · intro point
    have hscaleNegative : Tendsto (fun index => -scale index) atTop (𝓝 0) := by
      simpa only [neg_zero] using hscale.neg
    have hnormal : Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point.val
        (data.boundaryUnitNormal.value point)) atTop (𝓝 0) :=
      hscaleNegative.congr'
        ((hneumann point).mono fun _ hequal => hequal.symm)
    exact data.normalDerivative_eq_zero_of_limit sequence limit point (hderivative point.val) hnormal

theorem no_nonzero_normalized_regularized_limit [PreconnectedSpace M] [NoncompactSpace M]
    (data : SmoothInitialData M) (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (coefficient regularizer forcing : M → ℝ) (hcoefficient : Continuous coefficient)
    (hderivative : ∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index) point) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)))
    (hhessian : ∀ point ∈ (𝓡∂ 3).interior M,
      Tendsto (fun index => data.hessianTensor (sequence index) point) atTop
        (𝓝 (data.hessianTensor limit point)))
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M, ∀ᶠ index in atTop,
      -data.laplacian (sequence index) point = coefficient point *
        data.regularizedGradientNorm (sequence index) (fun other => scale index * regularizer other) point +
          scale index * forcing point)
    (hneumann : ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (hlimit : Tendsto limit (cocompact M) (𝓝 0)) (point : M) (hnonzero : limit point ≠ 0) : False :=
  hnonzero (data.zero_of_normalized_regularized_limit sequence limit hsmooth scale hscale coefficient
    regularizer forcing hcoefficient hderivative hhessian hequation hneumann hlimit point)

end SmoothInitialData

end

end JSPPenrose
