module

public import JSPPenrose.SurfaceLevelVariation
public import JSPPenrose.JointLevelMeanCurvature
public import JSPPenrose.ParameterCurveChain
public import JSPPenrose.ManifoldLevelCurve

/-!
The mean-curvature derivative along an actual curve in the moving level
set. The curve and its normal velocity are constructed from the local
inverse function theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_normal_level_meanCurvature_variation (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    let speed : S → ℝ := fun other => perturbation (surface.map other) /
      data.tangentNorm (surface.map other) (data.gradient function (surface.map other))
    ∃ curve : ℝ → M, curve 0 = surface.map point ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ curve 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) ∧
      (∀ᶠ parameter in 𝓝 (0 : ℝ), curve parameter ∈ chart.chart.source ∧
        function (curve parameter) - parameter * perturbation (curve parameter) = function (surface.map point)) ∧
      HasDerivAt
        (fun parameter : ℝ => data.levelMeanCurvature
          (fun other => function other - parameter * perturbation other) (curve parameter))
        (-surface.surfaceLaplacian data speed point -
          (data.ricciValue (surface.map point) (normal.value point) (normal.value point) +
            MetricContraction.normSq (normal.secondFundamentalForm point)) * speed point) 0 := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let speed : S → ℝ := fun other => perturbation (surface.map other) /
    data.tangentNorm (surface.map other) (data.gradient function (surface.map other))
  let joint : ℝ × M → ℝ := fun parameterPoint => data.levelMeanCurvature
    (fun other => function other - parameterPoint.1 * perturbation other) parameterPoint.2
  obtain ⟨curve, hcurveZero, hcurveSmooth, hcurveDerivative, hcurveLevel⟩ :=
    chart.exists_normal_moving_level_curve data function perturbation hfunction hperturbation hpoint hregular
  have hnormal := hagrees.self_of_nhds
  have hvelocity : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) := by
    simpa only [speed, hnormal] using hcurveDerivative
  have hjoint : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) joint (0, curve 0) := by
    rw [hcurveZero]
    exact (data.joint_levelMeanCurvature_smoothAt function perturbation hfunction hperturbation hregular).mdifferentiableAt (by simp)
  have hchain := hasDerivAt_parameter_curve joint curve 0 hjoint (speed point • normal.value point) hvelocity
  have hfixed := normal.regularLevel_meanCurvature_linearization chart hpoint function perturbation
    hfunction hperturbation hregular hagrees
  have hfixedDerivative : deriv (fun parameter => joint (parameter, curve 0)) 0 =
      -surface.surfaceLaplacian data speed point -
        (data.ricciValue (surface.map point) (normal.value point) (normal.value point) +
          MetricContraction.normSq (normal.secondFundamentalForm point)) * speed point -
        speed point * mvfderiv (I := 𝓡∂ 3) (data.levelMeanCurvature function)
          (surface.map point) (normal.value point) := by
    simpa only [joint, hcurveZero, speed] using hfixed.deriv
  have hspatial : (fun other => joint (0, other)) = data.levelMeanCurvature function := by
    funext other
    simp only [joint, zero_mul, sub_zero]
  refine ⟨curve, hcurveZero, hcurveSmooth, hvelocity, hcurveLevel, ?_⟩
  rw [hfixedDerivative, hspatial, hcurveZero, map_smul, smul_eq_mul] at hchain
  convert hchain using 1
  ring

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
