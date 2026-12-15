module

public import JSPPenrose.LevelMeanCurvatureVariation

/-!
Joint smoothness in the affine level parameter and the ambient point.
An explicit scalar polynomial formula avoids choosing parameter-dependent
frames or tangent-space identifications.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def affineGradientNormSquare (data : SmoothInitialData M)
    (function perturbation : M → ℝ) (parameterPoint : ℝ × M) : ℝ :=
  let parameter := parameterPoint.1
  let point := parameterPoint.2
  data.metric.inner point (data.gradient function point) (data.gradient function point) -
    2 * parameter * data.metric.inner point (data.gradient function point) (data.gradient perturbation point) +
    parameter ^ 2 * data.metric.inner point (data.gradient perturbation point) (data.gradient perturbation point)

def affineHessianGradientPair (data : SmoothInitialData M)
    (function perturbation : M → ℝ) (parameterPoint : ℝ × M) : ℝ :=
  let parameter := parameterPoint.1
  let point := parameterPoint.2
  let first := data.gradient function point
  let second := data.gradient perturbation point
  data.hessianTensor function point first first - parameter *
    (data.hessianTensor function point first second + data.hessianTensor function point second first +
      data.hessianTensor perturbation point first first) + parameter ^ 2 *
    (data.hessianTensor function point second second + data.hessianTensor perturbation point first second +
      data.hessianTensor perturbation point second first) - parameter ^ 3 *
    data.hessianTensor perturbation point second second

def affineLevelCurvature (data : SmoothInitialData M)
    (function perturbation : M → ℝ) (parameterPoint : ℝ × M) : ℝ :=
  let magnitude := Real.sqrt (data.affineGradientNormSquare function perturbation parameterPoint)
  (data.laplacian function parameterPoint.2 - parameterPoint.1 * data.laplacian perturbation parameterPoint.2) /
      magnitude - data.affineHessianGradientPair function perturbation parameterPoint / magnitude ^ 3

theorem affineGradientNormSquare_eq (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (parameter : ℝ) (point : M) :
    data.affineGradientNormSquare function perturbation (parameter, point) =
      data.metric.inner point
        (data.gradient (fun other => function other - parameter * perturbation other) point)
        (data.gradient (fun other => function other - parameter * perturbation other) point) := by
  rw [data.gradient_sub_smul_at function perturbation point
    (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp))]
  simp only [affineGradientNormSquare, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [data.metric.symm point (data.gradient perturbation point) (data.gradient function point)]
  ring

theorem affineHessianGradientPair_eq (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (parameter : ℝ) (point : M) :
    data.affineHessianGradientPair function perturbation (parameter, point) =
      data.hessianTensor (fun other => function other - parameter * perturbation other) point
        (data.gradient (fun other => function other - parameter * perturbation other) point)
        (data.gradient (fun other => function other - parameter * perturbation other) point) := by
  rw [data.hessianTensor_sub_smul function perturbation hfunction hperturbation,
    data.gradient_sub_smul_at function perturbation point
      (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp))]
  simp only [affineHessianGradientPair, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem affineLevelCurvature_eq (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (parameter : ℝ) (point : M) :
    data.affineLevelCurvature function perturbation (parameter, point) =
      data.levelMeanCurvature (fun other => function other - parameter * perturbation other) point := by
  rw [affineLevelCurvature,
    data.affineGradientNormSquare_eq function perturbation hfunction hperturbation,
    data.affineHessianGradientPair_eq function perturbation hfunction hperturbation,
    levelMeanCurvature, data.laplacian_sub_smul function perturbation hfunction hperturbation]
  simp only [unitGradient, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, tangentNorm,
    div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

theorem affineLevelCurvature_smoothAt (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    {point : M} (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (data.affineLevelCurvature function perturbation) (0, point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hfirst := data.gradient_smooth (hfunction point)
  have hsecond := data.gradient_smooth (hperturbation point)
  have hprojection : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun parameterPoint : ℝ × M => parameterPoint.2) ((0 : ℝ), point) := contMDiffAt_snd
  have hfirstPair := (hfirst.inner_bundle hfirst).comp ((0 : ℝ), point) hprojection
  have hmixedPair := (hfirst.inner_bundle hsecond).comp ((0 : ℝ), point) hprojection
  have hsecondPair := (hsecond.inner_bundle hsecond).comp ((0 : ℝ), point) hprojection
  have hparameter : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun parameterPoint : ℝ × M => parameterPoint.1) (0, point) := contMDiffAt_fst
  have hsquare : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (data.affineGradientNormSquare function perturbation) (0, point) :=
    (hfirstPair.sub ((contMDiffAt_const.mul hparameter).mul hmixedPair)).add
      ((hparameter.pow 2).mul hsecondPair)
  have hsquarePositive : 0 < data.affineGradientNormSquare function perturbation (0, point) := by
    simp only [affineGradientNormSquare, zero_mul, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact data.metric.pos point _ ((data.gradient_eq_zero_iff function point).not.mpr hregular)
  have hmagnitude : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun parameterPoint => Real.sqrt (data.affineGradientNormSquare function perturbation parameterPoint))
      (0, point) := (Real.contDiffAt_sqrt hsquarePositive.ne').contMDiffAt.comp (0, point) hsquare
  have hmagnitudeNonzero : Real.sqrt (data.affineGradientNormSquare function perturbation (0, point)) ≠ 0 :=
    (Real.sqrt_pos.2 hsquarePositive).ne'
  have hff := (data.hessianTensor_pairing_smooth (hfunction point) hfirst hfirst).comp
    (0, point) hprojection
  have hfh := (data.hessianTensor_pairing_smooth (hfunction point) hfirst hsecond).comp
    (0, point) hprojection
  have hhf := (data.hessianTensor_pairing_smooth (hfunction point) hsecond hfirst).comp
    (0, point) hprojection
  have hhh := (data.hessianTensor_pairing_smooth (hfunction point) hsecond hsecond).comp
    (0, point) hprojection
  have hpff := (data.hessianTensor_pairing_smooth (hperturbation point) hfirst hfirst).comp
    (0, point) hprojection
  have hpfh := (data.hessianTensor_pairing_smooth (hperturbation point) hfirst hsecond).comp
    (0, point) hprojection
  have hphf := (data.hessianTensor_pairing_smooth (hperturbation point) hsecond hfirst).comp
    (0, point) hprojection
  have hphh := (data.hessianTensor_pairing_smooth (hperturbation point) hsecond hsecond).comp
    (0, point) hprojection
  have hhessian : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (data.affineHessianGradientPair function perturbation) (0, point) :=
    ((hff.sub (hparameter.mul ((hfh.add hhf).add hpff))).add
      ((hparameter.pow 2).mul ((hhh.add hpfh).add hphf))).sub ((hparameter.pow 3).mul hphh)
  have hlaplacian := ((data.laplacian_smoothAt (hfunction point)).comp (0, point) hprojection).sub
    (hparameter.mul ((data.laplacian_smoothAt (hperturbation point)).comp (0, point) hprojection))
  exact (hlaplacian.div₀ hmagnitude hmagnitudeNonzero).sub
    (hhessian.div₀ (hmagnitude.pow 3) (pow_ne_zero 3 hmagnitudeNonzero))

theorem joint_levelMeanCurvature_smoothAt (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    {point : M} (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞
      (fun parameterPoint : ℝ × M => data.levelMeanCurvature
        (fun other => function other - parameterPoint.1 * perturbation other) parameterPoint.2)
      (0, point) := by
  apply (data.affineLevelCurvature_smoothAt function perturbation hfunction hperturbation hregular).congr_of_eventuallyEq
  exact Eventually.of_forall fun parameterPoint =>
    (data.affineLevelCurvature_eq function perturbation hfunction hperturbation
      parameterPoint.1 parameterPoint.2).symm

end

end JSPPenrose.SmoothInitialData
