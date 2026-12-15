module

public import JSPPenrose.MarginalStabilityVariation
public import JSPPenrose.PrescribedNormalSpeed

/-!
A prescribed smooth surface speed is realized by an actual normal curve in
an affine moving level set. The signed expansion derivative agrees with
the intrinsic stability operator applied to that speed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceGradient_eq_of_eventuallyEq (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : S → ℝ} {point : S}
    (hequal : first =ᶠ[𝓝 point] second) :
    surface.surfaceGradient data first point = surface.surfaceGradient data second point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hderivative : mvfderiv (I := 𝓡 2) first point =
      mvfderiv (I := 𝓡 2) second point := by
    ext vector
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) first point vector =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) second point vector
    exact congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative vector)
      (hequal.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))
  unfold surfaceGradient
  rw [hderivative]

theorem surfaceLaplacian_eq_of_eventuallyEq (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : S → ℝ} {point : S}
    (hequal : first =ᶠ[𝓝 point] second)
    (hsecond : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ second point) :
    surface.surfaceLaplacian data first point = surface.surfaceLaplacian data second point := by
  have hfirst : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ first point :=
    hsecond.congr_of_eventuallyEq hequal
  have hgradient : ∀ᶠ other in 𝓝 point,
      surface.surfaceGradient data first other = surface.surfaceGradient data second other := by
    filter_upwards [hequal.eventuallyEq_nhds] with other hother
    exact surface.surfaceGradient_eq_of_eventuallyEq data hother
  have hconnection := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((surface.surfaceGradient_smoothAt data hfirst).mdifferentiableAt (by simp))
    ((surface.surfaceGradient_smoothAt data hsecond).mdifferentiableAt (by simp))
    (by simp) hgradient
  exact congrArg (fun derivative : SurfaceTangent point →L[ℝ] SurfaceTangent point =>
    LinearMap.trace ℝ (SurfaceTangent point) derivative.toLinearMap) hconnection

theorem surfaceDriftOperator_eq_of_eventuallyEq (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (drift : SurfaceVectorField S)
    {first second : S → ℝ} {point : S} (hequal : first =ᶠ[𝓝 point] second)
    (hsecond : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ second point) :
    surface.surfaceDriftOperator data potential drift first point =
      surface.surfaceDriftOperator data potential drift second point := by
  unfold surfaceDriftOperator
  rw [surface.surfaceLaplacian_eq_of_eventuallyEq data hequal hsecond,
    surface.surfaceGradient_eq_of_eventuallyEq data hequal, hequal.self_of_nhds]

namespace UnitNormalField

variable [T2Space M] {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_prescribed_speed_nullExpansion_firstVariation
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other)
    (hmarginal : normal.nullExpansion sign point = 0)
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed) :
    ∃ perturbation : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation ∧
      HasCompactSupport perturbation ∧
      (∀ᶠ other in 𝓝 point, perturbation (surface.map other) /
        data.tangentNorm (surface.map other) (data.gradient function (surface.map other)) = speed other) ∧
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
  obtain ⟨perturbation, hperturbation, hcompact, hspeedAgreement⟩ :=
    surface.exists_ambient_perturbation_for_normal_speed data function hfunction speed hspeed point hregular
  obtain ⟨curve, hcurveZero, hcurveSmooth, hvelocity, hlevel, hvariation⟩ :=
    normal.exists_signed_nullExpansion_firstVariation_at_marginal sign chart hpoint function perturbation
      hfunction hperturbation hregular hagrees hmarginal
  refine ⟨perturbation, hperturbation, hcompact, hspeedAgreement,
    curve, hcurveZero, hcurveSmooth, ?_, hlevel, ?_⟩
  · simpa only [hspeedAgreement.self_of_nhds] using hvelocity
  · have hoperator := surface.surfaceDriftOperator_eq_of_eventuallyEq data
      (normal.stabilityPotential sign) (normal.signedStabilityDrift sign)
      hspeedAgreement (hspeed point)
    exact hvariation.congr_deriv hoperator

end UnitNormalField

end

end JSPPenrose.EmbeddedSurface
