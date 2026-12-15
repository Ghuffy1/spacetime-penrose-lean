module

public import JSPPenrose.JointLevelMeanCurvature
public import JSPPenrose.SurfaceMixedDivergence
public import JSPPenrose.LevelNormalAcceleration

/-!
The trace of the initial-data tensor along a moving regular level.
Its parameter and normal-direction derivatives use the actual normalized
gradient and the original metric connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def levelTensorTrace (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  data.intrinsicTrace data.secondFundamentalForm point -
    data.secondFundamentalForm point (data.unitGradient function point) (data.unitGradient function point)

def affineInitialTensorGradientPair (data : SmoothInitialData M)
    (function perturbation : M → ℝ) (parameterPoint : ℝ × M) : ℝ :=
  let parameter := parameterPoint.1
  let point := parameterPoint.2
  let first := data.gradient function point
  let second := data.gradient perturbation point
  data.secondFundamentalForm point first first -
    2 * parameter * data.secondFundamentalForm point first second +
    parameter ^ 2 * data.secondFundamentalForm point second second

theorem affineInitialTensorGradientPair_eq (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (parameter : ℝ) (point : M) :
    data.affineInitialTensorGradientPair function perturbation (parameter, point) =
      data.secondFundamentalForm point
        (data.gradient (fun other => function other - parameter * perturbation other) point)
        (data.gradient (fun other => function other - parameter * perturbation other) point) := by
  rw [data.gradient_sub_smul_at function perturbation point
    (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp))]
  simp only [affineInitialTensorGradientPair, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [data.tensor_symmetric point (data.gradient perturbation point) (data.gradient function point)]
  ring

theorem joint_levelTensorTrace_smoothAt (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    {point : M} (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun parameterPoint : ℝ × M => data.levelTensorTrace
        (fun other => function other - parameterPoint.1 * perturbation other) parameterPoint.2)
      (0, point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hfirst := data.gradient_smooth (hfunction point)
  have hsecond := data.gradient_smooth (hperturbation point)
  have hparameter : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun pair : ℝ × M => pair.1) (0, point) := contMDiffAt_fst
  have hprojection : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (Prod.snd : ℝ × M → M) ((0 : ℝ), point) := contMDiffAt_snd
  have hmetricFirst := (hfirst.inner_bundle hfirst).comp ((0 : ℝ), point) hprojection
  have hmetricMixed := (hfirst.inner_bundle hsecond).comp ((0 : ℝ), point) hprojection
  have hmetricSecond := (hsecond.inner_bundle hsecond).comp ((0 : ℝ), point) hprojection
  have hsquare : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (data.affineGradientNormSquare function perturbation) (0, point) :=
    (hmetricFirst.sub ((contMDiffAt_const.mul hparameter).mul hmetricMixed)).add
      ((hparameter.pow 2).mul hmetricSecond)
  have hnormNonzero : data.affineGradientNormSquare function perturbation (0, point) ≠ 0 := by
    simp only [affineGradientNormSquare, zero_mul, mul_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact (data.metric.pos point _ ((data.gradient_eq_zero_iff function point).not.mpr hregular)).ne'
  have hfirstPair := (tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt (x := point) hfirst hfirst).comp
    ((0 : ℝ), point) hprojection
  have hmixedPair := (tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt (x := point) hfirst hsecond).comp
    ((0 : ℝ), point) hprojection
  have hsecondPair := (tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt (x := point) hsecond hsecond).comp
    ((0 : ℝ), point) hprojection
  have hpairing : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (data.affineInitialTensorGradientPair function perturbation) (0, point) :=
    (hfirstPair.sub ((contMDiffAt_const.mul hparameter).mul hmixedPair)).add
      ((hparameter.pow 2).mul hsecondPair)
  have htrace := (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt (x := point)).comp
    ((0 : ℝ), point) hprojection
  apply (htrace.sub (hpairing.div₀ hsquare hnormNonzero)).congr_of_eventuallyEq
  have hsquareNear := hsquare.continuousAt.eventually_ne hnormNonzero
  filter_upwards [hsquareNear] with pair hpair
  change data.levelTensorTrace (fun other => function other - pair.1 * perturbation other) pair.2 = _
  have hnormNonzero : data.tangentNorm pair.2
      (data.gradient (fun other => function other - pair.1 * perturbation other) pair.2) ≠ 0 := by
    intro hzero
    have hsquareZero := data.tangentNorm_sq pair.2
      (data.gradient (fun other => function other - pair.1 * perturbation other) pair.2)
    rw [hzero, zero_pow (by norm_num : 2 ≠ 0)] at hsquareZero
    apply hpair
    rw [data.affineGradientNormSquare_eq function perturbation hfunction hperturbation]
    exact hsquareZero.symm
  change data.intrinsicTrace data.secondFundamentalForm pair.2 -
      data.secondFundamentalForm pair.2
        (data.unitGradient (fun other => function other - pair.1 * perturbation other) pair.2)
        (data.unitGradient (fun other => function other - pair.1 * perturbation other) pair.2) =
    data.intrinsicTrace data.secondFundamentalForm pair.2 -
      data.affineInitialTensorGradientPair function perturbation (pair.1, pair.2) /
        data.affineGradientNormSquare function perturbation (pair.1, pair.2)
  rw [data.affineInitialTensorGradientPair_eq function perturbation hfunction hperturbation,
    data.affineGradientNormSquare_eq function perturbation hfunction hperturbation]
  simp only [unitGradient, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← data.tangentNorm_sq]
  field_simp [hnormNonzero]

theorem normalDerivative_levelTensorTrace (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    let normal := data.unitGradient function
    mvfderiv (I := 𝓡∂ 3) (data.levelTensorTrace function) point (normal point) =
      mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) point (normal point) -
        data.secondFundamentalDerivative point (normal point) (normal point) (normal point) -
        2 * data.secondFundamentalForm point (normal point)
          (data.connection normal point (normal point)) := by
  let normal := data.unitGradient function
  have hnormal := data.unitGradient_smooth hfunction hregular
  have hnormalDiff := hnormal.mdifferentiableAt (by simp)
  have htensor := tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt (x := point) hnormal hnormal
  have htrace := data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt (x := point)
  have hcovariant := data.secondFundamentalDerivative_apply (normal point) hnormalDiff hnormalDiff
  unfold tensorDerivativeOnFields at hcovariant
  change mvfderiv (I := 𝓡∂ 3)
    (fun other => data.intrinsicTrace data.secondFundamentalForm other -
      data.secondFundamentalForm other (normal other) (normal other)) point (normal point) = _
  rw [mvfderiv_fun_sub (htrace.mdifferentiableAt (by simp)) (htensor.mdifferentiableAt (by simp)),
    ContinuousLinearMap.sub_apply]
  rw [data.tensor_symmetric point (data.connection normal point (normal point)) (normal point)] at hcovariant
  linarith

end SmoothInitialData

namespace EmbeddedSurface.UnitNormalField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem regularLevel_normalDerivative_tensorTrace (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) {function : M → ℝ}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hnormal : data.unitGradient function (surface.map point) = normal.value point) :
    mvfderiv (I := 𝓡∂ 3) (data.levelTensorTrace function)
        (surface.map point) (normal.value point) =
      surface.surfaceDivergence data normal.mixedTensorVector point -
        normal.secondFundamentalContraction point +
        normal.meanCurvature point * normal.normalTensorValue point -
        data.momentumCovector (surface.map point) (normal.value point) -
        2 * (data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))⁻¹ *
          data.secondFundamentalForm (surface.map point) (normal.value point)
            (surface.differential point (surface.surfaceGradient data
              ((fun other => data.tangentNorm other (data.gradient function other)) ∘ surface.map) point)) := by
  have h := data.normalDerivative_levelTensorTrace hfunction hregular
  dsimp only at h
  rw [hnormal] at h
  rw [normal.normalDerivative_trace_initialTensor chart hpoint,
    normal.acceleration_eq_surfaceGradient chart hpoint hfunction hregular hnormal,
    map_smul] at h
  simpa only [smul_eq_mul, mul_assoc] using h

end EmbeddedSurface.UnitNormalField

end

end JSPPenrose
