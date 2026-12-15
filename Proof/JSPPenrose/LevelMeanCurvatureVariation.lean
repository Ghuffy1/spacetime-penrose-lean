module

public import JSPPenrose.NormalizedGradientVariation
public import JSPPenrose.SurfaceHessianRestriction

/-!
The fixed-point derivative of the regular-level mean-curvature expression.
The affine variation changes both the Hessian and the unit normal.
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

theorem hessianTensor_sub_smul (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (parameter : ℝ) (point : M) :
    data.hessianTensor (fun other => function other - parameter * perturbation other) point =
      data.hessianTensor function point - parameter • data.hessianTensor perturbation point := by
  have hgradient : data.gradient (fun other => function other - parameter * perturbation other) =
      data.gradient function + (-parameter) • data.gradient perturbation := by
    funext other
    rw [data.gradient_sub_smul_at function perturbation other
      (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp))]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, neg_smul, sub_eq_add_neg]
  have hfirst := (data.gradient_smooth (hfunction point)).mdifferentiableAt (by simp)
  have hsecond := (data.gradient_smooth (hperturbation point)).mdifferentiableAt (by simp)
  have hsecondScaled : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other
        ((-parameter) • data.gradient perturbation other)) point :=
    (data.gradient_smooth (hperturbation point)).const_smul_section
  ext first second
  simp only [hessianTensor, hgradient]
  have hconnection : data.connection
      (data.gradient function + (-parameter) • data.gradient perturbation) point =
      data.connection (data.gradient function) point +
        (-parameter) • data.connection (data.gradient perturbation) point := by
    have hscaled : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
        (fun other => TotalSpace.mk' SpatialPoint other
          (((-parameter) • data.gradient perturbation) other)) point := by
      simpa only [Pi.smul_apply] using hsecondScaled.mdifferentiableAt (by simp)
    rw [data.connection.isCovariantDerivativeOnUniv.add hfirst hscaled,
      data.connection.isCovariantDerivativeOnUniv.smul_const (-parameter) hsecond]
  rw [hconnection]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul, sub_apply]
  ring

theorem laplacian_sub_smul (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (parameter : ℝ) (point : M) :
    data.laplacian (fun other => function other - parameter * perturbation other) point =
      data.laplacian function point - parameter * data.laplacian perturbation point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum function point basis,
    data.laplacian_eq_sum perturbation point basis]
  simp_rw [data.hessianTensor_sub_smul function perturbation hfunction hperturbation,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

def levelMeanCurvature (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  (data.laplacian function point -
    data.hessianTensor function point (data.unitGradient function point) (data.unitGradient function point)) /
    data.tangentNorm point (data.gradient function point)

theorem hasDerivAt_levelMeanCurvature (data : SmoothInitialData M)
    (function perturbation : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hperturbation : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbation)
    (point : M) (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    let normal := data.unitGradient function point
    let gradientNorm := data.tangentNorm point (data.gradient function point)
    let projectedGradient := MetricContraction.normalProjection normal (data.gradient perturbation point)
    HasDerivAt
      (fun parameter : ℝ => data.levelMeanCurvature
        (fun other => function other - parameter * perturbation other) point)
      ((-data.laplacian perturbation point + data.hessianTensor perturbation point normal normal) / gradientNorm +
        (data.hessianTensor function point projectedGradient normal +
          data.hessianTensor function point normal projectedGradient) / gradientNorm ^ 2 +
        data.levelMeanCurvature function point *
          mvfderiv (I := 𝓡∂ 3) perturbation point normal / gradientNorm) 0 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let normal := data.unitGradient function point
  let gradientNorm := data.tangentNorm point (data.gradient function point)
  let projectedGradient := MetricContraction.normalProjection normal (data.gradient perturbation point)
  have hnormPositive : 0 < gradientNorm := data.gradient_norm_pos hregular
  have hnormNonzero : gradientNorm ≠ 0 := hnormPositive.ne'
  have hnormal : HasDerivAt
      (fun parameter : ℝ => data.unitGradient (fun other => function other - parameter * perturbation other) point)
      (-gradientNorm⁻¹ • projectedGradient) 0 :=
    data.hasDerivAt_unitGradient_sub_smul function perturbation point
      (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp)) hregular
  have hnormalZero : data.unitGradient (fun other => function other - (0 : ℝ) * perturbation other) point =
      normal := by simp only [zero_mul, sub_zero]; rfl
  let normals : ℝ → SpatialTangent point := fun parameter =>
    data.unitGradient (fun other => function other - parameter * perturbation other) point
  letI : NormedAddCommGroup (SpatialTangent point →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (SpatialTangent point →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hhessian : HasDerivAt
      (fun parameter : ℝ => data.hessianTensor
        (fun other => function other - parameter * perturbation other) point)
      (-data.hessianTensor perturbation point) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (data.hessianTensor function point)).sub
      ((hasDerivAt_id (0 : ℝ)).smul_const (data.hessianTensor perturbation point))
    have hequal : (fun parameter : ℝ => data.hessianTensor
        (fun other => function other - parameter * perturbation other) point) =
        (fun parameter : ℝ => data.hessianTensor function point -
          parameter • data.hessianTensor perturbation point) := by
      funext parameter
      exact data.hessianTensor_sub_smul function perturbation hfunction hperturbation parameter point
    rw [hequal]
    simpa +instances only [Pi.sub_apply, id_eq, zero_sub, one_smul] using! h
  have hhessianNormal := HasDerivAt.clm_apply
    (F := SpatialTangent point) (G := SpatialTangent point →L[ℝ] ℝ) hhessian hnormal
  have hhessianPair := hhessianNormal.clm_apply hnormal
  have hlaplacian : HasDerivAt
      (fun parameter : ℝ => data.laplacian
        (fun other => function other - parameter * perturbation other) point)
      (-data.laplacian perturbation point) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (data.laplacian function point)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (data.laplacian perturbation point))
    have hequal : (fun parameter : ℝ => data.laplacian
        (fun other => function other - parameter * perturbation other) point) =
        (fun parameter : ℝ => data.laplacian function point -
          parameter * data.laplacian perturbation point) := by
      funext parameter
      exact data.laplacian_sub_smul function perturbation hfunction hperturbation parameter point
    rw [hequal]
    simpa +instances only [Pi.sub_apply, id_eq, zero_sub, one_mul] using! h
  have hnorm : HasDerivAt
      (fun parameter : ℝ => data.tangentNorm point
        (data.gradient (fun other => function other - parameter * perturbation other) point))
      (-mvfderiv (I := 𝓡∂ 3) perturbation point normal) 0 := by
    have hpath : HasDerivAt (fun parameter : ℝ => data.gradient function point -
        parameter • data.gradient perturbation point) (-data.gradient perturbation point) 0 := by
      simpa +instances only [Pi.sub_apply, id_eq, zero_sub, one_smul] using!
        (hasDerivAt_const (0 : ℝ) (data.gradient function point)).sub
          ((hasDerivAt_id (0 : ℝ)).smul_const (data.gradient perturbation point))
    have hsquare := hpath.norm_sq
    have hnormEquals (vector : SpatialTangent point) : data.tangentNorm point vector = ‖vector‖ := by
      rw [tangentNorm]
      change Real.sqrt (inner ℝ vector vector) = _
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h := hsquare.sqrt (by
      simpa only [zero_smul, sub_zero, ← hnormEquals] using pow_ne_zero 2 hnormNonzero)
    have hcoefficient :
        (2 * inner ℝ (data.gradient function point) (-data.gradient perturbation point)) /
          (2 * gradientNorm) = -mvfderiv (I := 𝓡∂ 3) perturbation point normal := by
      have hparallel : data.gradient function point = gradientNorm • normal := by
        dsimp only [normal]
        rw [unitGradient, smul_smul, mul_inv_cancel₀ hnormNonzero, one_smul]
      rw [hparallel, real_inner_smul_left, inner_neg_right,
        real_inner_comm (data.gradient perturbation point) normal]
      have hpair : inner ℝ (data.gradient perturbation point) normal =
          mvfderiv (I := 𝓡∂ 3) perturbation point normal :=
        data.gradient_pairing perturbation point normal
      rw [hpair]
      field_simp [hnormNonzero]
    have hnormPath : HasDerivAt
        (fun parameter : ℝ => data.tangentNorm point
          (data.gradient function point - parameter • data.gradient perturbation point))
        ((2 * inner ℝ (data.gradient function point) (-data.gradient perturbation point)) /
          (2 * gradientNorm)) 0 := by
      simpa only [zero_smul, sub_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
        ← hnormEquals, abs_of_nonneg (data.tangentNorm_nonneg _ _)] using h
    have hnormalized := hnormPath.congr_deriv hcoefficient
    simpa only [data.gradient_sub_smul_at function perturbation point
      (hfunction.mdifferentiableAt (by simp)) (hperturbation.mdifferentiableAt (by simp))]
      using hnormalized
  have hquotient := (hlaplacian.sub hhessianPair).div hnorm (by
    simpa only [zero_mul, sub_zero] using hnormNonzero)
  have hquotientFunction := hquotient.congr_of_eventuallyEq
    (f₁ := fun parameter : ℝ => data.levelMeanCurvature
      (fun other => function other - parameter * perturbation other) point)
    (Filter.Eventually.of_forall (fun parameter => rfl))
  apply hquotientFunction.congr_deriv
  simp only [Pi.sub_apply, zero_mul, sub_zero, hnormalZero, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  change ((-data.laplacian perturbation point -
      ((-data.hessianTensor perturbation point normal normal +
        (-gradientNorm⁻¹) * data.hessianTensor function point projectedGradient normal) +
        (-gradientNorm⁻¹) * data.hessianTensor function point normal projectedGradient)) * gradientNorm -
      (data.laplacian function point - data.hessianTensor function point normal normal) *
        (-mvfderiv (I := 𝓡∂ 3) perturbation point normal)) / gradientNorm ^ 2 = _
  change _ = (-data.laplacian perturbation point + data.hessianTensor perturbation point normal normal) /
      gradientNorm +
    (data.hessianTensor function point projectedGradient normal +
      data.hessianTensor function point normal projectedGradient) / gradientNorm ^ 2 +
    ((data.laplacian function point - data.hessianTensor function point normal normal) / gradientNorm) *
      mvfderiv (I := 𝓡∂ 3) perturbation point normal / gradientNorm
  field_simp [hnormNonzero]
  ring

end SmoothInitialData

end

end JSPPenrose
