module

public import JSPPenrose.SurfaceConnection
public import JSPPenrose.LevelSetMeanCurvature
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The second fundamental form of an embedded surface, with the convention
`B(v,w) = g(∇_v ν,w)`. The tangent adjoint is taken for the actual induced
metric. It supplies the shape operator and its trace is the existing mean
curvature. Local normal extensions give the same tensor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def tangentAdjoint (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) : SpatialTangent (surface.map point) →L[ℝ] SurfaceTangent point :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  (surface.differential point).adjoint

theorem tangentAdjoint_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S)
    (ambient : SpatialTangent (surface.map point)) (tangent : SurfaceTangent point) :
    surface.inducedMetric data point (surface.tangentAdjoint data point ambient) tangent =
      data.metric.inner (surface.map point) ambient (surface.differential point tangent) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  exact (surface.differential point).adjoint_inner_left tangent ambient

theorem tangentAdjoint_differential (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) (tangent : SurfaceTangent point) :
    surface.tangentAdjoint data point (surface.differential point tangent) = tangent := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro test
  change surface.inducedMetric data point
      (surface.tangentAdjoint data point (surface.differential point tangent)) test =
    surface.inducedMetric data point tangent test
  rw [surface.tangentAdjoint_pairing]
  rfl

theorem tangentAdjoint_normal (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S)
    {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    surface.tangentAdjoint data point normal = 0 := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro test
  change surface.inducedMetric data point (surface.tangentAdjoint data point normal) test =
    surface.inducedMetric data point 0 test
  rw [surface.tangentAdjoint_pairing, hnormal.2 test]
  simp

theorem differential_tangentAdjoint (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S)
    {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    (surface.differential point).comp (surface.tangentAdjoint data point) =
      MetricContraction.normalProjection normal := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  ext ambient
  have htangent : MetricContraction.normalProjection normal ambient ∈
      surface.tangentPlane point := by
    rw [surface.tangentPlane_eq_normalKernel data point hnormal]
    exact MetricContraction.inner_normalProjection hnormal.1 ambient
  obtain ⟨tangent, htangent⟩ := htangent
  have hadjoint : surface.tangentAdjoint data point ambient = tangent := by
    calc
      surface.tangentAdjoint data point ambient =
          surface.tangentAdjoint data point
            (MetricContraction.normalProjection normal ambient) := by
        rw [MetricContraction.normalProjection_apply, map_sub, map_smul,
          surface.tangentAdjoint_normal data point hnormal, smul_zero, sub_zero]
      _ = tangent := by
        rw [← htangent]
        exact surface.tangentAdjoint_differential data point tangent
  change surface.differential point (surface.tangentAdjoint data point ambient) = _
  rw [hadjoint]
  exact htangent

namespace UnitNormalField

variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def secondFundamentalForm (normal : surface.UnitNormalField data) (point : S) :
    SurfaceTangent point →L[ℝ] SurfaceTangent point →L[ℝ] ℝ :=
  (data.metric.inner (surface.map point)).bilinearComp
    ((data.connection (normal.extension point) (surface.map point)).comp
      (surface.differential point))
    (surface.differential point)

theorem secondFundamentalForm_apply (normal : surface.UnitNormalField data)
    (point : S) (first second : SurfaceTangent point) :
    normal.secondFundamentalForm point first second =
      data.metric.inner (surface.map point)
        (data.connection (normal.extension point) (surface.map point)
          (surface.differential point first))
        (surface.differential point second) := rfl

theorem secondFundamentalForm_eq_of_extension (normal : surface.UnitNormalField data)
    (point : S) (extension : SpatialVectorField M)
    (hsmooth : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (extension x)) (surface.map point))
    (hagrees : ∀ᶠ other in 𝓝 point, extension (surface.map other) = normal.value other)
    (first second : SurfaceTangent point) :
    normal.secondFundamentalForm point first second =
      data.metric.inner (surface.map point)
        (data.connection extension (surface.map point) (surface.differential point first))
        (surface.differential point second) := by
  rw [normal.secondFundamentalForm_apply]
  have hequal : ∀ᶠ other in 𝓝 point,
      normal.extension point (surface.map other) = extension (surface.map other) := by
    filter_upwards [normal.extension_agrees point, hagrees] with other hfirst hsecond
    exact hfirst.trans hsecond.symm
  rw [surface.connection_eq_on_tangent_of_eventuallyEq_on_surface data point
    ((normal.extension_smooth point).mdifferentiableAt (by simp)) hsmooth hequal first]

theorem derivative_normal_orthogonal (normal : surface.UnitNormalField data)
    (point : S) (tangent : SurfaceTangent point) :
    data.metric.inner (surface.map point) (normal.value point)
      (data.connection (normal.extension point) (surface.map point)
        (surface.differential point tangent)) = 0 := by
  let field := normal.extension point
  have hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (field x)) (surface.map point) :=
    (normal.extension_smooth point).mdifferentiableAt (by simp)
  have hsquare := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (x := surface.map point) (by simp))
    hfield hfield
  have hagrees : ∀ᶠ other in 𝓝 point,
      data.metric.inner (surface.map other) (field (surface.map other))
        (field (surface.map other)) = (1 : ℝ) := by
    filter_upwards [normal.extension_agrees point] with other hother
    change data.metric.inner (surface.map other)
      (normal.extension point (surface.map other))
      (normal.extension point (surface.map other)) = 1
    rw [hother]
    exact (normal.isUnitNormal other).1
  have hzero := surface.scalarDerivative_eq_of_eventuallyEq_on_surface point
    hsquare (mdifferentiableAt_const (c := (1 : ℝ))) hagrees tangent
  simp only [mvfderiv_const, zero_apply] at hzero
  have hmetric := data.connection_metricDerivative_zero
    (surface.differential point tangent) hfield hfield
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetric
  change mvfderiv (I := 𝓡∂ 3)
      (fun x => data.metric.inner x (field x) (field x)) (surface.map point)
      (surface.differential point tangent) -
    data.metric.inner (surface.map point)
      (data.connection field (surface.map point) (surface.differential point tangent))
      (field (surface.map point)) -
    data.metric.inner (surface.map point) (field (surface.map point))
      (data.connection field (surface.map point) (surface.differential point tangent)) = 0
      at hmetric
  rw [hzero] at hmetric
  have hvalue : field (surface.map point) = normal.value point :=
    normal.extension_value point
  rw [hvalue, data.metric.symm (surface.map point)
    (data.connection field (surface.map point) (surface.differential point tangent))
    (normal.value point)] at hmetric
  change data.metric.inner (surface.map point) (normal.value point)
    (data.connection field (surface.map point) (surface.differential point tangent)) = 0
  linarith

def shapeOperator (normal : surface.UnitNormalField data) (point : S) :
    SurfaceTangent point →L[ℝ] SurfaceTangent point :=
  (surface.tangentAdjoint data point).comp
    ((data.connection (normal.extension point) (surface.map point)).comp
      (surface.differential point))

theorem shapeOperator_pairing (normal : surface.UnitNormalField data)
    (point : S) (first second : SurfaceTangent point) :
    surface.inducedMetric data point (normal.shapeOperator point first) second =
      normal.secondFundamentalForm point first second := by
  exact surface.tangentAdjoint_pairing data point _ second

theorem shapeOperator_weingarten (normal : surface.UnitNormalField data)
    (point : S) (tangent : SurfaceTangent point) :
    surface.differential point (normal.shapeOperator point tangent) =
      data.connection (normal.extension point) (surface.map point)
        (surface.differential point tangent) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change ((surface.differential point).comp (surface.tangentAdjoint data point))
    (data.connection (normal.extension point) (surface.map point)
      (surface.differential point tangent)) = _
  rw [surface.differential_tangentAdjoint data point (normal.isUnitNormal point)]
  exact MetricContraction.normalProjection_fixed (normal.derivative_normal_orthogonal point tangent)

theorem normalComponent_connection_of_tangent (normal : surface.UnitNormalField data)
    (point : S) (extension : SpatialVectorField M)
    (hsmooth : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (extension x)) (surface.map point))
    (htangent : ∀ᶠ other in 𝓝 point,
      data.metric.inner (surface.map other) (normal.value other)
        (extension (surface.map other)) = 0)
    (first second : SurfaceTangent point)
    (hvalue : extension (surface.map point) = surface.differential point second) :
    data.metric.inner (surface.map point) (normal.value point)
      (data.connection extension (surface.map point) (surface.differential point first)) =
        -normal.secondFundamentalForm point first second := by
  let field := normal.extension point
  have hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (field x)) (surface.map point) :=
    (normal.extension_smooth point).mdifferentiableAt (by simp)
  have hpairing := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (x := surface.map point) (by simp))
    hfield hsmooth
  have hequal : ∀ᶠ other in 𝓝 point,
      data.metric.inner (surface.map other) (field (surface.map other))
        (extension (surface.map other)) = (0 : ℝ) := by
    filter_upwards [normal.extension_agrees point, htangent] with other hnormal hother
    change data.metric.inner (surface.map other)
      (normal.extension point (surface.map other)) (extension (surface.map other)) = 0
    rwa [hnormal]
  have hzero := surface.scalarDerivative_eq_of_eventuallyEq_on_surface point
    hpairing (mdifferentiableAt_const (c := (0 : ℝ))) hequal first
  have hmetric := data.connection_metricDerivative_zero
    (surface.differential point first) hfield hsmooth
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetric
  have hfieldValue : field (surface.map point) = normal.value point :=
    normal.extension_value point
  rw [hzero] at hmetric
  simp only [mvfderiv_const, zero_apply] at hmetric
  rw [hfieldValue, hvalue] at hmetric
  change 0 - normal.secondFundamentalForm point first second -
    data.metric.inner (surface.map point) (normal.value point)
      (data.connection extension (surface.map point) (surface.differential point first)) = 0
      at hmetric
  linarith

theorem secondFundamentalForm_eq_levelSet (normal : surface.UnitNormalField data)
    {function : M → ℝ} (point : S)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other)
    (first second : SurfaceTangent point) :
    normal.secondFundamentalForm point first second =
      data.hessianTensor function (surface.map point)
        (surface.differential point first) (surface.differential point second) /
          data.tangentNorm (surface.map point) (data.gradient function (surface.map point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let scalar : M → ℝ := fun other =>
    (data.tangentNorm other (data.gradient function other))⁻¹
  have hnorm := (data.gradient_norm_pos hregular).ne'
  have hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) scalar (surface.map point) :=
    ((data.gradientNorm_smoothAt hfunction hregular).inv₀ hnorm).mdifferentiableAt (by simp)
  have hgradient := (data.gradient_smooth hfunction).mdifferentiableAt (by simp)
  have hconnection : data.connection (data.unitGradient function) (surface.map point) =
      scalar (surface.map point) • data.connection (data.gradient function) (surface.map point) +
        (mvfderiv (I := 𝓡∂ 3) scalar (surface.map point)).smulRight
          (data.gradient function (surface.map point)) :=
    data.connection.isCovariantDerivativeOnUniv.leibniz hgradient hscalar
  have hparallel : data.gradient function (surface.map point) =
      data.tangentNorm (surface.map point) (data.gradient function (surface.map point)) •
        normal.value point := by
    rw [← hagrees.self_of_nhds, SmoothInitialData.unitGradient, smul_smul,
      mul_inv_cancel₀ hnorm, one_smul]
  have hzero : data.metric.inner (surface.map point)
      (data.gradient function (surface.map point)) (surface.differential point second) = 0 := by
    rw [hparallel, map_smul, ContinuousLinearMap.smul_apply,
      (normal.isUnitNormal point).2 second, smul_zero]
  rw [normal.secondFundamentalForm_eq_of_extension point (data.unitGradient function)
    ((data.unitGradient_smooth hfunction hregular).mdifferentiableAt (by simp)) hagrees,
    hconnection]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, hzero, smul_zero,
    add_zero, smul_eq_mul, mul_zero]
  change (data.tangentNorm (surface.map point) (data.gradient function (surface.map point)))⁻¹ *
    data.hessianTensor function (surface.map point)
      (surface.differential point first) (surface.differential point second) = _
  rw [div_eq_mul_inv, mul_comm]

theorem raiseIndex_secondFundamentalForm (normal : surface.UnitNormalField data)
    (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    MetricContraction.raiseIndex (normal.secondFundamentalForm point) =
      normal.shapeOperator point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  ext first
  apply ext_inner_right ℝ
  intro second
  rw [MetricContraction.raiseIndex_inner]
  exact (normal.shapeOperator_pairing point first second).symm

theorem trace_secondFundamentalForm (normal : surface.UnitNormalField data)
    (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    MetricContraction.trace (normal.secondFundamentalForm point) =
      normal.meanCurvature point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [MetricContraction.trace, normal.raiseIndex_secondFundamentalForm]
  have hcycle := LinearMap.trace_comp_comm'
    ((data.connection (normal.extension point) (surface.map point)).comp
      (surface.differential point)).toLinearMap
    (surface.tangentAdjoint data point).toLinearMap
  change LinearMap.trace ℝ (SurfaceTangent point)
    ((surface.tangentAdjoint data point).comp
      ((data.connection (normal.extension point) (surface.map point)).comp
        (surface.differential point))).toLinearMap = _
  simp only [ContinuousLinearMap.toLinearMap_comp] at hcycle ⊢
  rw [hcycle]
  have hprojection := surface.differential_tangentAdjoint data point
    (normal.isUnitNormal point)
  change LinearMap.trace ℝ (SpatialTangent (surface.map point))
    (((data.connection (normal.extension point) (surface.map point)).comp
      (surface.differential point)).comp
      (surface.tangentAdjoint data point)).toLinearMap = _
  rw [ContinuousLinearMap.comp_assoc, hprojection]
  change MetricContraction.tangentialOperatorTrace
    (data.connection (normal.extension point) (surface.map point)) (normal.value point) = _
  unfold meanCurvature EmbeddedSurface.meanCurvature
  rw [normal.extension_value]

theorem meanCurvature_eq_secondFundamentalForm_sum {ι : Type*} [Fintype ι]
    (normal : surface.UnitNormalField data) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis ι ℝ (SurfaceTangent point),
      normal.meanCurvature point = ∑ i, normal.secondFundamentalForm point (basis i) (basis i) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  rw [← normal.trace_secondFundamentalForm]
  exact MetricContraction.trace_eq_sum _ basis

end UnitNormalField

end

end JSPPenrose.EmbeddedSurface
