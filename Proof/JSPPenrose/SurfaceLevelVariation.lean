module

public import JSPPenrose.LevelSetRiccati
public import JSPPenrose.SurfaceLaplacianQuotient

/-!
The regular-level mean-curvature linearization, including the normal
base-point contribution. The speed is the perturbation divided by the
actual gradient norm of the defining function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

private theorem levelMeanCurvature_eq (normal : surface.UnitNormalField data)
    {function : M → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other) :
    data.levelMeanCurvature function (surface.map point) = normal.meanCurvature point := by
  have h := normal.meanCurvature_eq_of_extension point (data.unitGradient function)
    ((data.unitGradient_smooth hfunction hregular).mdifferentiableAt (by simp)) hagrees
  rw [EmbeddedSurface.meanCurvature,
    data.tangentialTrace_connection_unitGradient hfunction hregular] at h
  exact h.symm

private theorem acceleration_divergence_formula (normal : surface.UnitNormalField data)
    {magnitude : S → ℝ} {point : S}
    (hmagnitude : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ magnitude point)
    (hnonzero : magnitude point ≠ 0) :
    surface.surfaceDivergence data
        ((fun other => (magnitude other)⁻¹) • surface.surfaceGradient data magnitude) point =
      surface.surfaceLaplacian data magnitude point / magnitude point -
        surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
          (surface.surfaceGradient data magnitude point) / magnitude point ^ 2 := by
  rw [surface.surfaceDivergence_mul_gradient data
    ((hmagnitude.inv₀ hnonzero).mdifferentiableAt (by simp)) hmagnitude,
    surface.surfaceGradient_inverse data (hmagnitude.mdifferentiableAt (by simp)) hnonzero]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hnonzero]
  ring

theorem regularLevel_meanCurvature_linearization (normal : surface.UnitNormalField data)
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
    HasDerivAt
      (fun parameter : ℝ => data.levelMeanCurvature
        (fun other => function other - parameter * perturbation other) (surface.map point))
      (-surface.surfaceLaplacian data speed point -
        (data.ricciValue (surface.map point) (normal.value point) (normal.value point) +
          MetricContraction.normSq (normal.secondFundamentalForm point)) * speed point -
        speed point * mvfderiv (I := 𝓡∂ 3) (data.levelMeanCurvature function)
          (surface.map point) (normal.value point)) 0 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let magnitudeAmbient : M → ℝ := fun other => data.tangentNorm other (data.gradient function other)
  let magnitude := magnitudeAmbient ∘ surface.map
  let value := perturbation ∘ surface.map
  let acceleration : SurfaceVectorField S := fun other =>
    (magnitude other)⁻¹ • surface.surfaceGradient data magnitude other
  have hmagnitudeAmbient := data.gradientNorm_smoothAt (hfunction (surface.map point)) hregular
  have hmagnitude := hmagnitudeAmbient.comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  have hvalue := hperturbation.contMDiffAt.comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  have hnorm : magnitude point ≠ 0 := (data.gradient_norm_pos hregular).ne'
  have hnormal := hagrees.self_of_nhds
  have hfixed := data.hasDerivAt_levelMeanCurvature function perturbation hfunction hperturbation
    (surface.map point) hregular
  have hrestriction := normal.surfaceLaplacian_restriction chart hpoint perturbation
    (hperturbation (surface.map point))
  have hcurvature := normal.levelMeanCurvature_eq (hfunction (surface.map point)) hregular hagrees
  have hbulk : -data.laplacian perturbation (surface.map point) +
      data.hessianTensor perturbation (surface.map point) (normal.value point) (normal.value point) =
    -surface.surfaceLaplacian data value point - normal.meanCurvature point *
      mvfderiv (I := 𝓡∂ 3) perturbation (surface.map point) (normal.value point) := by
    change surface.surfaceLaplacian data value point = _ at hrestriction
    linarith
  have hriccati := normal.regularLevel_meanCurvature_riccati chart hpoint hfunction hregular hagrees
  have hdivergence := normal.acceleration_divergence_formula hmagnitude hnorm
  have hquotient := surface.surfaceLaplacian_quotient data hvalue hmagnitude hnorm
  have hdivergenceLocal : surface.surfaceDivergence data acceleration point =
        surface.surfaceLaplacian data magnitude point / magnitude point -
          surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
            (surface.surfaceGradient data magnitude point) / magnitude point ^ 2 := hdivergence
  have hriccatiLocal : mvfderiv (I := 𝓡∂ 3) (data.levelMeanCurvature function)
        (surface.map point) (normal.value point) =
        surface.surfaceDivergence data acceleration point -
          surface.inducedMetric data point (acceleration point) (acceleration point) -
          MetricContraction.normSq (normal.secondFundamentalForm point) -
          data.ricciValue (surface.map point) (normal.value point) (normal.value point) := hriccati
  have hquotientLocal : surface.surfaceLaplacian data (fun other => value other / magnitude other) point =
        surface.surfaceLaplacian data value point / magnitude point -
          value point * surface.surfaceLaplacian data magnitude point / magnitude point ^ 2 -
          2 * surface.inducedMetric data point (surface.surfaceGradient data value point)
            (surface.surfaceGradient data magnitude point) / magnitude point ^ 2 +
          2 * value point * surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
            (surface.surfaceGradient data magnitude point) / magnitude point ^ 3 := hquotient
  have hprojected := surface.differential_surfaceGradient_eq_projection data normal perturbation point
    (hperturbation.mdifferentiableAt (by simp))
  have hcross : data.hessianTensor function (surface.map point)
      (MetricContraction.normalProjection (normal.value point)
        (data.gradient perturbation (surface.map point))) (normal.value point) =
      surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
        (surface.surfaceGradient data value point) := by
    rw [← hprojected, ← hnormal,
      ← data.gradientNorm_derivative (hfunction (surface.map point)) hregular]
    have hchain := mvfderiv_comp_apply point
      (hmagnitudeAmbient.mdifferentiableAt (by simp))
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      (surface.surfaceGradient data value point)
    change mvfderiv (I := 𝓡∂ 3) magnitudeAmbient (surface.map point)
      (mfderiv (𝓡 2) (𝓡∂ 3) surface.map point (surface.surfaceGradient data value point)) = _
    rw [← hchain, ← surface.surfaceGradient_pairing]
  have hcrossReverse : data.hessianTensor function (surface.map point)
      (normal.value point) (MetricContraction.normalProjection (normal.value point)
        (data.gradient perturbation (surface.map point))) =
      surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
        (surface.surfaceGradient data value point) := by
    rw [data.hessianTensor_symmetric_in_chart chart hpoint (hfunction (surface.map point))]
    exact hcross
  have haccelerationNorm : surface.inducedMetric data point (acceleration point) (acceleration point) =
      surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
        (surface.surfaceGradient data magnitude point) / magnitude point ^ 2 := by
    simp only [acceleration, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [hnorm] <;> ring
  change HasDerivAt _ _ 0
  have hcoefficient :
      -surface.surfaceLaplacian data (fun other => value other / magnitude other) point -
        (data.ricciValue (surface.map point) (normal.value point) (normal.value point) +
          MetricContraction.normSq (normal.secondFundamentalForm point)) *
            (value point / magnitude point) -
        (value point / magnitude point) * mvfderiv (I := 𝓡∂ 3) (data.levelMeanCurvature function)
          (surface.map point) (normal.value point) =
      (-data.laplacian perturbation (surface.map point) +
          data.hessianTensor perturbation (surface.map point)
            (data.unitGradient function (surface.map point))
            (data.unitGradient function (surface.map point))) / magnitude point +
        (data.hessianTensor function (surface.map point)
            (MetricContraction.normalProjection (data.unitGradient function (surface.map point))
              (data.gradient perturbation (surface.map point)))
            (data.unitGradient function (surface.map point)) +
          data.hessianTensor function (surface.map point)
            (data.unitGradient function (surface.map point))
            (MetricContraction.normalProjection (data.unitGradient function (surface.map point))
              (data.gradient perturbation (surface.map point)))) / magnitude point ^ 2 +
        data.levelMeanCurvature function (surface.map point) *
          mvfderiv (I := 𝓡∂ 3) perturbation (surface.map point)
            (data.unitGradient function (surface.map point)) / magnitude point := by
    simp only [hnormal, hcross, hcrossReverse, hcurvature]
    change -surface.surfaceLaplacian data (fun other => value other / magnitude other) point -
        (data.ricciValue (surface.map point) (normal.value point) (normal.value point) +
          MetricContraction.normSq (normal.secondFundamentalForm point)) *
          (value point / magnitude point) -
        (value point / magnitude point) * mvfderiv (I := 𝓡∂ 3) (data.levelMeanCurvature function)
          (surface.map point) (normal.value point) = _
    rw [hquotientLocal, hriccatiLocal]
    change _ = (-data.laplacian perturbation (surface.map point) +
          data.hessianTensor perturbation (surface.map point) (normal.value point) (normal.value point)) /
        magnitude point +
      (surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
          (surface.surfaceGradient data value point) +
        surface.inducedMetric data point (surface.surfaceGradient data magnitude point)
          (surface.surfaceGradient data value point)) / magnitude point ^ 2 +
      normal.meanCurvature point *
        mvfderiv (I := 𝓡∂ 3) perturbation (surface.map point) (normal.value point) / magnitude point
    rw [hdivergenceLocal, haccelerationNorm]
    rw [surface.inducedMetric_symmetric data point
      (surface.surfaceGradient data value point) (surface.surfaceGradient data magnitude point)]
    rw [hbulk]
    field_simp [hnorm] <;> ring
  exact hfixed.congr_deriv hcoefficient.symm

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
