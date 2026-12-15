module

public import JSPPenrose.MovingLevelMeanVariation
public import JSPPenrose.NormalTensorVariation
public import JSPPenrose.SurfaceStabilityGap
public import JSPPenrose.SurfaceGroundState

/-!
The actual pointwise first variation of either signed null expansion at a
marginal surface. The same constructed normal curve is used for the mean
curvature and the tangential initial-data tensor trace.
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

theorem signedStabilityDrift_normSq (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    surface.inducedMetric data point (normal.signedStabilityDrift sign point)
      (normal.signedStabilityDrift sign point) = normal.mixedTensorNormSq point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hnorm : ‖normal.mixedTensorVector point‖ = ‖normal.mixedTensorCovector point‖ :=
    (InnerProductSpace.toDual ℝ (SurfaceTangent point)).symm.norm_map _
  change inner ℝ (sign.factor • normal.mixedTensorVector point)
    (sign.factor • normal.mixedTensorVector point) = ‖normal.mixedTensorCovector point‖ ^ 2
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
  cases sign <;> norm_num [HorizonSign.factor]

theorem signedStabilityDrift_divergence (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    surface.surfaceDivergence data (normal.signedStabilityDrift sign) point =
      sign.factor * surface.surfaceDivergence data normal.mixedTensorVector point := by
  have hconstant : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun _ : S => sign.factor) point :=
    mdifferentiableAt_const
  have h := surface.surfaceDivergence_smul data hconstant
    (normal.mixedTensorVector_smooth.mdifferentiableAt (by simp))
  have hfield : (fun _ : S => sign.factor) • normal.mixedTensorVector =
      sign.factor • normal.mixedTensorVector := by
    funext other
    rfl
  rw [hfield] at h
  simpa only [signedStabilityDrift, mvfderiv_const, ContinuousLinearMap.zero_apply, add_zero] using h

theorem exists_signed_nullExpansion_firstVariation_at_marginal
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other)
    (hmarginal : normal.nullExpansion sign point = 0) :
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
            (fun other => function other - parameter * perturbation other) (curve parameter) +
          sign.factor * data.levelTensorTrace
            (fun other => function other - parameter * perturbation other) (curve parameter))
        (surface.surfaceDriftOperator data (normal.stabilityPotential sign)
          (normal.signedStabilityDrift sign) speed point) 0 := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let speed : S → ℝ := fun other => perturbation (surface.map other) /
    data.tangentNorm (surface.map other) (data.gradient function (surface.map other))
  obtain ⟨curve, hcurveZero, hcurveSmooth, hcurveVelocity, hcurveLevel, hmean⟩ :=
    normal.exists_normal_level_meanCurvature_variation chart hpoint function perturbation
      hfunction hperturbation hregular hagrees
  have htensor := normal.hasDerivAt_levelTensorTrace_on_normal_curve chart hpoint function perturbation
    hfunction hperturbation hregular hagrees.self_of_nhds curve hcurveZero hcurveVelocity
  have hsum := hmean.add (htensor.const_mul sign.factor)
  refine ⟨curve, hcurveZero, hcurveSmooth, hcurveVelocity, hcurveLevel, ?_⟩
  convert hsum using 1
  · have hpotential := normal.stabilityPotential_eq_at_marginal sign chart hpoint hmarginal
    have hmeanTrace := normal.nullExpansion_eq_mean_add_tangentialTrace sign point
    rw [hmarginal] at hmeanTrace
    have hnorm := normal.signedStabilityDrift_normSq sign point
    have hdivergence := normal.signedStabilityDrift_divergence sign point
    change surface.surfaceDriftOperator data (normal.stabilityPotential sign)
      (normal.signedStabilityDrift sign) speed point = _
    unfold EmbeddedSurface.surfaceDriftOperator
    rw [hpotential, hnorm, hdivergence]
    change -surface.surfaceLaplacian data speed point +
        2 * surface.inducedMetric data point (sign.factor • normal.mixedTensorVector point)
          (surface.surfaceGradient data speed point) + _ = _
    rw [map_smul, ContinuousLinearMap.smul_apply, normal.mixedTensorVector_pairing]
    have hcancel : (normal.meanCurvature point + sign.factor * normal.tangentialTensorTrace point) *
        normal.normalTensorValue point * speed point = 0 := by
      rw [← hmeanTrace]
      ring
    cases sign <;>
      simp only [HorizonSign.factor, SmoothInitialData.ricciTensor_apply, speed,
        ContinuousLinearMap.smul_apply, smul_eq_mul, one_mul, neg_one_mul] at hcancel ⊢ <;>
      nlinarith [hcancel]

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
