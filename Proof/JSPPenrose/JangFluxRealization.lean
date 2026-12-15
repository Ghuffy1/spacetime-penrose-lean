module

public import JSPPenrose.RegularizedJang
public import JSPPenrose.ConnectionRiccati
public import JSPPenrose.LevelNormalAcceleration

/-!
The intrinsic graph expression is the actual divergence of its
normalized gradient. Its linearized principal coefficient acts on
the covariant gradient derivative and is uniformly elliptic wherever
the intrinsic gradient has a bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def jangFlux (data : SmoothInitialData M) (function : M → ℝ) : SpatialVectorField M :=
  fun point => (data.jangWeight function point)⁻¹ • data.gradient function point

def jangPrincipal (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    SpatialTangent point →L[ℝ] SpatialTangent point :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  Jang.graphPrincipal (data.gradient function point)

theorem jangWeight_smooth (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.jangWeight function) := by
  have hsmooth := data.regularizedGradientNorm_smooth function (fun _ => 1) hfunction
    contMDiff_const (fun _ => zero_lt_one)
  have hequal : data.jangWeight function = data.regularizedGradientNorm function (fun _ => 1) := by
    funext point
    simp only [jangWeight, regularizedGradientNorm, one_pow, add_comm]
  rw [hequal]
  exact hsmooth

theorem jangFlux_smooth (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint point (data.jangFlux function point)) := by
  intro point
  exact (((data.jangWeight_smooth function hfunction) point).inv₀
    (data.jangWeight_pos function point).ne').smul_section (data.gradient_smooth (hfunction point))

theorem jangWeight_derivative (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (data.jangWeight function) point direction =
      data.hessianTensor function point direction (data.gradient function point) /
        data.jangWeight function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := (data.gradient_smooth (hfunction point)).mdifferentiableAt (by simp)
  have hweight := ((data.jangWeight_smooth function hfunction) point).mdifferentiableAt (by simp)
  have hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other)) point :=
    hgradient.inner_bundle hgradient
  have hsquare := congrArg (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative direction)
    (mvfderiv_fun_mul hweight hweight)
  have hequal : (fun other => data.jangWeight function other * data.jangWeight function other) =
      (fun other => 1 + data.metric.inner other (data.gradient function other) (data.gradient function other)) := by
    funext other
    change (Real.sqrt (1 + data.tangentNorm other (data.gradient function other) ^ 2)) *
      (Real.sqrt (1 + data.tangentNorm other (data.gradient function other) ^ 2)) = _
    rw [← pow_two, Real.sq_sqrt (by positivity), data.tangentNorm_sq]
  rw [hequal, mvfderiv_fun_add mdifferentiableAt_const hinner, mvfderiv_const] at hsquare
  simp only [zero_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hsquare
  have hmetric := data.connection_metricDerivative_zero direction hgradient hgradient
  unfold tensorDerivativeOnFields at hmetric
  rw [data.metric.symm point (data.gradient function point)
    (data.connection (data.gradient function) point direction)] at hmetric
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other))
      point direction - data.hessianTensor function point direction (data.gradient function point) -
      data.hessianTensor function point direction (data.gradient function point) = 0 at hmetric
  apply (eq_div_iff (data.jangWeight_pos function point).ne').mpr
  linarith

theorem connection_jangFlux (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M)
    (direction : SpatialTangent point) :
    data.connection (data.jangFlux function) point direction =
      (data.jangWeight function point)⁻¹ • data.connection (data.gradient function) point direction -
        ((data.jangWeight function point ^ 3)⁻¹ *
          data.hessianTensor function point direction (data.gradient function point)) •
            data.gradient function point := by
  have hweight := ((data.jangWeight_smooth function hfunction) point).mdifferentiableAt (by simp)
  have hnonzero := (data.jangWeight_pos function point).ne'
  have hconnection := congrArg (fun derivative : SpatialTangent point →L[ℝ] SpatialTangent point =>
      derivative direction)
    (data.connection.isCovariantDerivativeOnUniv.leibniz
      ((data.gradient_smooth (hfunction point)).mdifferentiableAt (by simp)) (hweight.inv hnonzero))
  change data.connection (data.jangFlux function) point direction = _ at hconnection
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply] at hconnection
  change data.connection (data.jangFlux function) point direction =
    (data.jangWeight function point)⁻¹ • data.connection (data.gradient function) point direction +
      mvfderiv (I := 𝓡∂ 3) (fun other => (data.jangWeight function other)⁻¹) point direction •
        data.gradient function point at hconnection
  rw [inverse_scalar_derivative hweight hnonzero direction,
    data.jangWeight_derivative function hfunction point direction] at hconnection
  rw [hconnection]
  have hcoefficient : -(data.jangWeight function point ^ 2)⁻¹ *
      (data.hessianTensor function point direction (data.gradient function point) /
        data.jangWeight function point) =
      -((data.jangWeight function point ^ 3)⁻¹ *
        data.hessianTensor function point direction (data.gradient function point)) := by
    field_simp [hnonzero]
  rw [hcoefficient, neg_smul, sub_eq_add_neg]

theorem connection_jangFlux_eq_principal (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M) :
    data.connection (data.jangFlux function) point =
      (data.jangPrincipal function point).comp (data.connection (data.gradient function) point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  ext direction
  rw [data.connection_jangFlux function hfunction point direction]
  change _ = (Jang.graphPrincipal (data.gradient function point))
    (data.connection (data.gradient function) point direction)
  have hpair : inner ℝ (data.gradient function point)
      (data.connection (data.gradient function) point direction) =
        data.hessianTensor function point direction (data.gradient function point) := by
    change data.metric.inner point (data.gradient function point)
      (data.connection (data.gradient function) point direction) = _
    rw [data.hessianTensor_apply, data.metric.symm]
  simp only [Jang.graphPrincipal, Jang.graphWeight, jangWeight,
    data.tangentNorm_eq_bundle_norm, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, hpair]

theorem vectorDivergence_jangFlux (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M) :
    data.vectorDivergence (data.jangFlux function) point = data.jangMeanCurvature function point := by
  let gradient := data.gradient function point
  let weight := data.jangWeight function point
  let covector : SpatialTangent point →L[ℝ] ℝ := (data.hessianTensor function point).flip gradient
  have hconnection : data.connection (data.jangFlux function) point =
      weight⁻¹ • data.connection (data.gradient function) point -
        (weight ^ 3)⁻¹ • covector.smulRight gradient := by
    ext direction
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, smul_smul,
      weight, gradient, covector] using
        data.connection_jangFlux function hfunction point direction
  unfold vectorDivergence
  rw [hconnection]
  change LinearMap.trace ℝ (SpatialTangent point)
    (weight⁻¹ • (data.connection (data.gradient function) point).toLinearMap -
      (weight ^ 3)⁻¹ • covector.toLinearMap.smulRight gradient) = _
  rw [map_sub, map_smul, map_smul, LinearMap.trace_smulRight, data.trace_connection_gradient]
  change weight⁻¹ * data.laplacian function point - (weight ^ 3)⁻¹ *
    data.hessianTensor function point gradient gradient = _
  unfold jangMeanCurvature
  dsimp only [weight, gradient]
  ring

theorem jangPrincipal_uniform_ellipticity (data : SmoothInitialData M) (function : M → ℝ)
    (point : M) (bound : ℝ) (hbound : data.tangentNorm point (data.gradient function point) ≤ bound)
    (vector : SpatialTangent point) :
    (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3 * data.tangentNorm point vector ^ 2 ≤
      data.metric.inner point vector (data.jangPrincipal function point vector) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnorm : ‖data.gradient function point‖ ≤ bound := by
    rwa [data.tangentNorm_eq_bundle_norm] at hbound
  rw [data.tangentNorm_eq_bundle_norm]
  change (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3 * ‖vector‖ ^ 2 ≤
    inner ℝ vector (Jang.graphPrincipal (data.gradient function point) vector)
  exact Jang.graphPrincipal_uniform_ellipticity (data.gradient function point) vector hnorm

end

end JSPPenrose.SmoothInitialData
