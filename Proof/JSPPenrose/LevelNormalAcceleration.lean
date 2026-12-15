module

public import JSPPenrose.NormalizedGradientVariation
public import JSPPenrose.ManifoldLieDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The acceleration of the normalized gradient of a regular defining function.
The scalar Hessian symmetry and gradient-norm derivative follow from the
actual torsion-free metric connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold FiberBundle
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hessianTensor_symmetric_in_chart (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    {function : M → ℝ} (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (first second : SpatialTangent point) :
    data.hessianTensor function point first second =
      data.hessianTensor function point second first := by
  let firstField := extend SpatialPoint first
  let secondField := extend SpatialPoint second
  have hfirst := contMDiffAt_extend (𝓡∂ 3) SpatialPoint first (k := ∞)
  have hsecond := contMDiffAt_extend (𝓡∂ 3) SpatialPoint second (k := ∞)
  have hfirstFormula := data.hessianTensor_apply_of_field hfunction
    (hsecond.mdifferentiableAt (by simp)) first
  have hsecondFormula := data.hessianTensor_apply_of_field hfunction
    (hfirst.mdifferentiableAt (by simp)) second
  have hbracket := chart.scalarLieBracket_apply hpoint function firstField secondField
    (hfunction.of_le (by simp)) (hfirst.of_le (by simp)) (hsecond.of_le (by simp))
  have htorsion := data.connection_torsion_free
    (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
  have hderivative := congrArg
    (fun vector : SpatialTangent point => mvfderiv (I := 𝓡∂ 3) function point vector) htorsion
  simp only [firstField, secondField, extend_apply_self, map_sub] at hfirstFormula hsecondFormula hbracket hderivative
  linarith

theorem gradientNorm_derivative (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3)
        (fun other => data.tangentNorm other (data.gradient function other)) point direction =
      data.hessianTensor function point direction (data.unitGradient function point) := by
  let magnitude : M → ℝ := fun other => data.tangentNorm other (data.gradient function other)
  have hnorm : magnitude point ≠ 0 := (data.gradient_norm_pos hregular).ne'
  have hgradient := (data.gradient_smooth hfunction).mdifferentiableAt (by simp)
  have hmagnitude := (data.gradientNorm_smoothAt hfunction hregular).mdifferentiableAt (by simp)
  have hparallel : data.gradient function point =
      magnitude point • data.unitGradient function point := by
    rw [unitGradient, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hsquare := congrArg (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative direction)
    (mvfderiv_fun_mul hmagnitude hmagnitude)
  have hequal : (fun other => magnitude other * magnitude other) =
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other)) := by
    funext other
    exact (pow_two (magnitude other)).symm.trans (data.tangentNorm_sq other _)
  rw [hequal] at hsquare
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hsquare
  have hmetric := data.connection_metricDerivative_zero direction hgradient hgradient
  unfold tensorDerivativeOnFields at hmetric
  rw [data.metric.symm point (data.gradient function point)
    (data.connection (data.gradient function) point direction)] at hmetric
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other))
      point direction - data.hessianTensor function point direction (data.gradient function point) -
      data.hessianTensor function point direction (data.gradient function point) = 0 at hmetric
  rw [hparallel] at hmetric
  simp only [map_smul, smul_eq_mul] at hmetric
  apply (mul_left_cancel₀ hnorm)
  linarith

theorem inverse_scalar_derivative {magnitude : M → ℝ} {point : M}
    (hmagnitude : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) magnitude point)
    (hnorm : magnitude point ≠ 0) (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (fun other => (magnitude other)⁻¹) point direction =
      -(magnitude point ^ 2)⁻¹ * mvfderiv (I := 𝓡∂ 3) magnitude point direction := by
  have hinverse : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun scalar : ℝ => scalar⁻¹) (magnitude point) :=
    (hasFDerivAt_inv hnorm).differentiableAt.mdifferentiableAt
  have hchain := mvfderiv_comp_apply point hinverse hmagnitude direction
  change mvfderiv (I := 𝓡∂ 3) (fun other => (magnitude other)⁻¹) point direction = _ at hchain
  rw [hchain, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun scalar : ℝ => scalar⁻¹) (magnitude point)
    (mvfderiv (I := 𝓡∂ 3) magnitude point direction) = _
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using
    congrArg (fun derivative : ℝ →L[ℝ] ℝ =>
      derivative (mvfderiv (I := 𝓡∂ 3) magnitude point direction))
      (hasFDerivAt_inv hnorm).fderiv

theorem unitGradient_connection (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (direction : SpatialTangent point) :
    let magnitude := data.tangentNorm point (data.gradient function point)
    data.connection (data.unitGradient function) point direction =
      magnitude⁻¹ • data.connection (data.gradient function) point direction -
        (magnitude⁻¹ * data.hessianTensor function point direction
          (data.unitGradient function point)) • data.unitGradient function point := by
  let magnitude : M → ℝ := fun other => data.tangentNorm other (data.gradient function other)
  have hnorm : magnitude point ≠ 0 := (data.gradient_norm_pos hregular).ne'
  have hgradient := (data.gradient_smooth hfunction).mdifferentiableAt (by simp)
  have hmagnitude := (data.gradientNorm_smoothAt hfunction hregular).mdifferentiableAt (by simp)
  have hconnection := congrArg (fun derivative : SpatialTangent point →L[ℝ] SpatialTangent point =>
      derivative direction)
    (data.connection.isCovariantDerivativeOnUniv.leibniz hgradient (hmagnitude.inv hnorm))
  change data.connection (data.unitGradient function) point direction = _ at hconnection
  have hparallel : data.gradient function point =
      magnitude point • data.unitGradient function point := by
    rw [unitGradient, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply] at hconnection
  change data.connection (data.unitGradient function) point direction =
    (magnitude point)⁻¹ • data.connection (data.gradient function) point direction +
      mvfderiv (I := 𝓡∂ 3) (fun other => (magnitude other)⁻¹) point direction •
        data.gradient function point at hconnection
  rw [inverse_scalar_derivative hmagnitude hnorm direction,
    data.gradientNorm_derivative hfunction hregular direction] at hconnection
  have hscaled : (-(magnitude point ^ 2)⁻¹ *
      data.hessianTensor function point direction (data.unitGradient function point)) •
      data.gradient function point =
      ((-(magnitude point ^ 2)⁻¹ *
        data.hessianTensor function point direction (data.unitGradient function point)) *
        magnitude point) • data.unitGradient function point := by
    simpa only [smul_smul] using congrArg
      (fun vector : SpatialTangent point => (-(magnitude point ^ 2)⁻¹ *
        data.hessianTensor function point direction (data.unitGradient function point)) • vector)
      hparallel
  have hcoefficient : (-(magnitude point ^ 2)⁻¹ *
      data.hessianTensor function point direction (data.unitGradient function point)) *
      magnitude point = -((magnitude point)⁻¹ *
        data.hessianTensor function point direction (data.unitGradient function point)) := by
    field_simp [hnorm] <;> ring
  rw [hscaled, hcoefficient, neg_smul, ← sub_eq_add_neg] at hconnection
  exact hconnection

theorem unitGradient_acceleration (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    {function : M → ℝ} (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    data.connection (data.unitGradient function) point (data.unitGradient function point) =
      (data.tangentNorm point (data.gradient function point))⁻¹ •
        MetricContraction.normalProjection (data.unitGradient function point)
          (data.gradient (fun other => data.tangentNorm other (data.gradient function other)) point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro vector
  change data.metric.inner point
      (data.connection (data.unitGradient function) point (data.unitGradient function point)) vector = _
  rw [data.unitGradient_connection hfunction hregular]
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (data.tangentNorm point (data.gradient function point))⁻¹ *
      data.hessianTensor function point (data.unitGradient function point) vector -
    ((data.tangentNorm point (data.gradient function point))⁻¹ *
      data.hessianTensor function point (data.unitGradient function point)
        (data.unitGradient function point)) *
      data.metric.inner point (data.unitGradient function point) vector = _
  rw [data.hessianTensor_symmetric_in_chart chart hpoint hfunction
    (data.unitGradient function point) vector]
  rw [← data.gradientNorm_derivative hfunction hregular vector,
    ← data.gradientNorm_derivative hfunction hregular (data.unitGradient function point)]
  simp only [MetricContraction.normalProjection_apply, inner_sub_left, inner_smul_left,
    inner_smul_right]
  change _ = (data.tangentNorm point (data.gradient function point))⁻¹ *
    (data.metric.inner point
      (data.gradient (fun other => data.tangentNorm other (data.gradient function other)) point) vector -
    data.metric.inner point (data.unitGradient function point)
      (data.gradient (fun other => data.tangentNorm other (data.gradient function other)) point) *
    data.metric.inner point (data.unitGradient function point) vector)
  rw [data.metric.symm point (data.unitGradient function point)
    (data.gradient (fun other => data.tangentNorm other (data.gradient function other)) point)]
  simp only [data.gradient_pairing]
  ring

end SmoothInitialData

namespace EmbeddedSurface.UnitNormalField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem acceleration_eq_surfaceGradient (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) {function : M → ℝ}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hnormal : data.unitGradient function (surface.map point) = normal.value point) :
    data.connection (data.unitGradient function) (surface.map point) (normal.value point) =
      (data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))⁻¹ •
        surface.differential point (surface.surfaceGradient data
          ((fun other => data.tangentNorm other (data.gradient function other)) ∘ surface.map) point) := by
  have hmagnitude := (data.gradientNorm_smoothAt hfunction hregular).mdifferentiableAt (by simp)
  rw [surface.differential_surfaceGradient_eq_projection data normal _ point hmagnitude,
    ← hnormal]
  exact data.unitGradient_acceleration chart hpoint hfunction hregular

end EmbeddedSurface.UnitNormalField

end

end JSPPenrose
