module

public import JSPPenrose.LevelTensorTrace
public import JSPPenrose.ParameterCurveChain
public import JSPPenrose.SurfaceLaplacianQuotient

/-!
The tensor-trace derivative along a curve with the actual normal velocity.
The two derivatives of the defining-function norm cancel in the intrinsic
surface gradient of the speed.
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

theorem hasDerivAt_levelTensorTrace_on_normal_curve (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hnormal : data.unitGradient function (surface.map point) = normal.value point)
    (curve : ℝ → M) (hcurveZero : curve 0 = surface.map point)
    (hcurveDerivative : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((perturbation (surface.map point) /
          data.tangentNorm (surface.map point) (data.gradient function (surface.map point))) •
          normal.value point))) :
    HasDerivAt
      (fun parameter : ℝ => data.levelTensorTrace
        (fun other => function other - parameter * perturbation other) (curve parameter))
      (2 * data.secondFundamentalForm (surface.map point) (normal.value point)
          (surface.differential point (surface.surfaceGradient data
            (fun other => perturbation (surface.map other) /
              data.tangentNorm (surface.map other) (data.gradient function (surface.map other))) point)) +
        (surface.surfaceDivergence data normal.mixedTensorVector point -
          normal.secondFundamentalContraction point + normal.meanCurvature point * normal.normalTensorValue point -
          data.momentumCovector (surface.map point) (normal.value point)) *
          (perturbation (surface.map point) /
            data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))) 0 := by
  let magnitudeAmbient : M → ℝ := fun other => data.tangentNorm other (data.gradient function other)
  let magnitude := magnitudeAmbient ∘ surface.map
  let value := perturbation ∘ surface.map
  let speed : S → ℝ := fun other => value other / magnitude other
  let joint : ℝ × M → ℝ := fun pair => data.levelTensorTrace
    (fun other => function other - pair.1 * perturbation other) pair.2
  have hmagnitude := (data.gradientNorm_smoothAt (hfunction (surface.map point)) hregular).comp
    point surface.smoothEmbedding.contMDiff.contMDiffAt
  have hvalue := hperturbation.contMDiffAt.comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  have hnorm : magnitude point ≠ 0 := (data.gradient_norm_pos hregular).ne'
  have hjoint : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) joint (0, curve 0) := by
    rw [hcurveZero]
    exact (data.joint_levelTensorTrace_smoothAt function perturbation hfunction hperturbation hregular).mdifferentiableAt (by simp)
  have hchain := hasDerivAt_parameter_curve joint curve 0 hjoint
    (speed point • normal.value point) hcurveDerivative
  have hfixed := normal.hasDerivAt_initialTensor_tangentialTrace function perturbation point
    (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp)) hregular hnormal
  have hfixedDerivative : deriv (fun parameter => joint (parameter, curve 0)) 0 =
      2 * (magnitude point)⁻¹ * data.secondFundamentalForm (surface.map point) (normal.value point)
        (surface.differential point (surface.surfaceGradient data value point)) := by
    simpa only [joint, hcurveZero, SmoothInitialData.levelTensorTrace, magnitude, magnitudeAmbient, value, Function.comp_apply]
      using hfixed.deriv
  have hspatial : (fun other => joint (0, other)) = data.levelTensorTrace function := by
    funext other
    simp only [joint, zero_mul, sub_zero]
  rw [hfixedDerivative, hspatial, hcurveZero, map_smul, smul_eq_mul,
    normal.regularLevel_normalDerivative_tensorTrace chart hpoint
      (hfunction (surface.map point)) hregular hnormal] at hchain
  have hspeedProduct : speed = value * (fun other => (magnitude other)⁻¹) := by
    funext other
    exact div_eq_mul_inv _ _
  have hgradient : surface.surfaceGradient data speed point =
      (magnitude point)⁻¹ • surface.surfaceGradient data value point -
        (value point / magnitude point ^ 2) • surface.surfaceGradient data magnitude point := by
    rw [hspeedProduct, surface.surfaceGradient_mul data
      (hvalue.mdifferentiableAt (by simp)) ((hmagnitude.inv₀ hnorm).mdifferentiableAt (by simp)),
      surface.surfaceGradient_inverse data (hmagnitude.mdifferentiableAt (by simp)) hnorm]
    simp only [smul_smul]
    have hcoefficient : value point * (-(magnitude point ^ 2)⁻¹) =
        -(value point / magnitude point ^ 2) := by rw [div_eq_mul_inv]; ring
    rw [hcoefficient, neg_smul, sub_eq_add_neg, add_comm]
  change HasDerivAt _ _ 0
  convert hchain using 1
  change 2 * data.secondFundamentalForm (surface.map point) (normal.value point)
    (surface.differential point (surface.surfaceGradient data speed point)) +
    (surface.surfaceDivergence data normal.mixedTensorVector point - normal.secondFundamentalContraction point +
      normal.meanCurvature point * normal.normalTensorValue point -
      data.momentumCovector (surface.map point) (normal.value point)) * (value point / magnitude point) = _
  rw [hgradient]
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change _ = 2 * (magnitude point)⁻¹ * data.secondFundamentalForm (surface.map point) (normal.value point)
      (surface.differential point (surface.surfaceGradient data value point)) +
    (value point / magnitude point) *
      (surface.surfaceDivergence data normal.mixedTensorVector point - normal.secondFundamentalContraction point +
        normal.meanCurvature point * normal.normalTensorValue point -
        data.momentumCovector (surface.map point) (normal.value point) -
        2 * (magnitude point)⁻¹ * data.secondFundamentalForm (surface.map point) (normal.value point)
          (surface.differential point (surface.surfaceGradient data magnitude point)))
  field_simp [hnorm] <;> ring

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
