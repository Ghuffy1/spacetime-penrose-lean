module

public import JSPPenrose.Hessian
public import JSPPenrose.SurfaceNormalField

/-!
The mean curvature of a regular level set is the tangential trace of
the Hessian divided by the gradient norm. All derivatives use the
original metric and its Levi-Civita connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.MetricContraction

noncomputable section

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem tangentialOperatorTrace_add (first second : V →L[ℝ] V) (normal : V) :
    tangentialOperatorTrace (first + second) normal =
      tangentialOperatorTrace first normal + tangentialOperatorTrace second normal := by
  simp only [tangentialOperatorTrace_eq, ContinuousLinearMap.add_apply, inner_add_right]
  change LinearMap.trace ℝ V (first.toLinearMap + second.toLinearMap) - _ = _
  rw [map_add]
  ring

theorem tangentialOperatorTrace_smul (scalar : ℝ) (operator : V →L[ℝ] V) (normal : V) :
    tangentialOperatorTrace (scalar • operator) normal =
      scalar * tangentialOperatorTrace operator normal := by
  simp only [tangentialOperatorTrace_eq, ContinuousLinearMap.smul_apply, inner_smul_right]
  change LinearMap.trace ℝ V (scalar • operator.toLinearMap) - _ = _
  rw [map_smul]
  simp only [smul_eq_mul]
  ring

theorem tangentialOperatorTrace_smulRight_parallel
    (functional : V →L[ℝ] ℝ) (normal : V) (hunit : inner ℝ normal normal = 1)
    (scalar : ℝ) :
    tangentialOperatorTrace (functional.smulRight (scalar • normal)) normal = 0 := by
  rw [tangentialOperatorTrace_eq]
  change LinearMap.trace ℝ V (functional.toLinearMap.smulRight (scalar • normal)) -
    inner ℝ normal (functional normal • (scalar • normal)) = 0
  rw [LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, map_smul, inner_smul_right, hunit, mul_one, smul_eq_mul]
  ring

end

end JSPPenrose.MetricContraction

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradientNorm_smoothAt (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun other => data.tangentNorm other (data.gradient function other)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_smooth hfunction
  have hnonzero := (data.gradient_eq_zero_iff function point).not.mpr hregular
  have hsquare := hgradient.inner_bundle hgradient
  have hsqrt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sqrt
      (data.metric.inner point (data.gradient function point) (data.gradient function point)) :=
    (Real.contDiffAt_sqrt (ne_of_gt (data.metric.pos point _ hnonzero))).contMDiffAt
  exact hsqrt.comp point hsquare

theorem trace_connection_gradient (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    LinearMap.trace ℝ (SpatialTangent point) (data.connection (data.gradient function) point).toLinearMap =
      data.laplacian function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [LinearMap.trace_eq_sum_inner _ basis, data.laplacian_eq_sum function point basis]
  apply Finset.sum_congr rfl
  intro index _
  exact data.metric.symm point _ _

theorem tangentialTrace_connection_unitGradient
    (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    (letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩;
      MetricContraction.tangentialOperatorTrace (data.connection (data.unitGradient function) point)
        (data.unitGradient function point)) =
      (data.laplacian function point -
        data.hessianTensor function point (data.unitGradient function point) (data.unitGradient function point)) /
          data.tangentNorm point (data.gradient function point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let scalar : M → ℝ := fun other => (data.tangentNorm other (data.gradient function other))⁻¹
  have hnorm := (data.gradient_norm_pos hregular).ne'
  have hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar point :=
    ((data.gradientNorm_smoothAt hfunction hregular).inv₀ hnorm).mdifferentiableAt (by simp)
  have hgradient := (data.gradient_smooth hfunction).mdifferentiableAt (by simp)
  have hconnection : data.connection (data.unitGradient function) point =
      scalar point • data.connection (data.gradient function) point +
        (mvfderiv (I := 𝓡∂ 3) scalar point).smulRight (data.gradient function point) :=
    data.connection.isCovariantDerivativeOnUniv.leibniz hgradient hscalar
  have hparallel : data.gradient function point =
      data.tangentNorm point (data.gradient function point) • data.unitGradient function point := by
    rw [unitGradient, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  have hzero : MetricContraction.tangentialOperatorTrace
      ((mvfderiv (I := 𝓡∂ 3) scalar point).smulRight (data.gradient function point))
      (data.unitGradient function point) = 0 := by
    rw [hparallel]
    exact MetricContraction.tangentialOperatorTrace_smulRight_parallel _ _
      (data.unitGradient_unit hregular) _
  rw [hconnection, MetricContraction.tangentialOperatorTrace_add,
    MetricContraction.tangentialOperatorTrace_smul, hzero, add_zero,
    MetricContraction.tangentialOperatorTrace_eq, data.trace_connection_gradient]
  rw [show inner ℝ (data.unitGradient function point)
      (data.connection (data.gradient function) point (data.unitGradient function point)) =
        data.hessianTensor function point (data.unitGradient function point) (data.unitGradient function point)
      from data.metric.symm point _ _]
  change (data.tangentNorm point (data.gradient function point))⁻¹ * _ = _
  rw [div_eq_mul_inv, mul_comm]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem meanCurvature_unitGradient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {function : M → ℝ} (point : S)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0) :
    surface.meanCurvature data (data.unitGradient function) point =
      (data.laplacian function (surface.map point) -
        data.hessianTensor function (surface.map point)
          (data.unitGradient function (surface.map point)) (data.unitGradient function (surface.map point))) /
            data.tangentNorm (surface.map point) (data.gradient function (surface.map point)) :=
  data.tangentialTrace_connection_unitGradient hfunction hregular

theorem UnitNormalField.meanCurvature_eq_levelSet
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) {function : M → ℝ} (point : S)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other) :
    normal.meanCurvature point =
      (data.laplacian function (surface.map point) -
        data.hessianTensor function (surface.map point)
          (data.unitGradient function (surface.map point)) (data.unitGradient function (surface.map point))) /
            data.tangentNorm (surface.map point) (data.gradient function (surface.map point)) := by
  rw [normal.meanCurvature_eq_of_extension point (data.unitGradient function)
    ((data.unitGradient_smooth hfunction hregular).mdifferentiableAt (by simp)) hagrees]
  exact surface.meanCurvature_unitGradient data point hfunction hregular

end

end JSPPenrose.EmbeddedSurface
