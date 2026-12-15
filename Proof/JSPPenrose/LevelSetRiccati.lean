module

public import JSPPenrose.ConnectionTraceDerivative
public import JSPPenrose.LevelNormalAcceleration
public import JSPPenrose.SurfaceHessianRestriction
public import JSPPenrose.LevelMeanCurvatureVariation

/-!
The normal derivative of the mean curvature of a regular level foliation.
All ambient and surface derivatives use the actual metric connections.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

private theorem scalar_mvfderiv_eq_of_eventuallyEq
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {first second : M → ℝ} {point : M} (hequal : first =ᶠ[𝓝 point] second) :
    mvfderiv (I := 𝓡∂ 3) first point = mvfderiv (I := 𝓡∂ 3) second point := by
  apply ContinuousLinearMap.ext
  intro vector
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) first point vector =
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) second point vector
  exact congrArg (fun derivative => derivative vector)
    (hequal.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)))

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem unitField_connection_orthogonal (data : SmoothInitialData M)
    {normal : SpatialVectorField M} {point : M}
    (hnormal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (normal other)) point)
    (hunit : ∀ᶠ other in 𝓝 point, data.metric.inner other (normal other) (normal other) = 1)
    (direction : SpatialTangent point) :
    data.metric.inner point (normal point) (data.connection normal point direction) = 0 := by
  have hequal : (fun other => data.metric.inner other (normal other) (normal other))
      =ᶠ[𝓝 point] (fun _ : M => (1 : ℝ)) := hunit
  have hderivative := hequal.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ))
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (normal other) (normal other)) point =
    mvfderiv (I := 𝓡∂ 3) (fun _ : M => (1 : ℝ)) point at hderivative
  have hderivativeValue := congrArg
    (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative direction) hderivative
  rw [mvfderiv_const, zero_apply] at hderivativeValue
  have hmetric := data.connection_metricDerivative_zero direction hnormal hnormal
  unfold tensorDerivativeOnFields at hmetric
  rw [hderivativeValue, data.metric.symm point (data.connection normal point direction) (normal point)]
    at hmetric
  linarith

theorem vectorDivergence_unitGradient (data : SmoothInitialData M)
    {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    data.vectorDivergence (data.unitGradient function) point =
      (data.laplacian function point - data.hessianTensor function point
        (data.unitGradient function point) (data.unitGradient function point)) /
        data.tangentNorm point (data.gradient function point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hregularNear : ∀ᶠ other in 𝓝 point,
      mvfderiv (I := 𝓡∂ 3) function other ≠ 0 := by
    have hnormNear := (data.gradientNorm_smoothAt hfunction hregular).continuousAt.eventually_ne
      (data.gradient_norm_pos hregular).ne'
    filter_upwards [hnormNear] with other hnorm
    intro hzero
    have hgradient := (data.gradient_eq_zero_iff function other).mpr hzero
    exact hnorm (by rw [hgradient, data.tangentNorm_zero])
  have hunit : ∀ᶠ other in 𝓝 point, data.metric.inner other
      (data.unitGradient function other) (data.unitGradient function other) = 1 :=
    hregularNear.mono fun other hother => data.unitGradient_unit hother
  have horthogonal := data.unitField_connection_orthogonal
    ((data.unitGradient_smooth hfunction hregular).mdifferentiableAt (by simp))
    hunit (data.unitGradient function point)
  have htrace := data.tangentialTrace_connection_unitGradient hfunction hregular
  rw [MetricContraction.tangentialOperatorTrace_eq] at htrace
  change data.vectorDivergence (data.unitGradient function) point -
    data.metric.inner point (data.unitGradient function point)
      (data.connection (data.unitGradient function) point (data.unitGradient function point)) = _
    at htrace
  simpa only [horthogonal, sub_zero] using htrace

end SmoothInitialData

namespace EmbeddedSurface.UnitNormalField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem squaredConnection_trace (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) (field : SpatialVectorField M)
    (hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) (surface.map point))
    (hagrees : ∀ᶠ other in 𝓝 point, field (surface.map other) = normal.value other)
    (hunit : ∀ᶠ other in 𝓝 (surface.map point),
      data.metric.inner other (field other) (field other) = 1) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    LinearMap.trace ℝ (SpatialTangent (surface.map point))
        ((data.connection field (surface.map point)).comp
          (data.connection field (surface.map point))).toLinearMap =
      MetricContraction.normSq (normal.secondFundamentalForm point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let connection := data.connection field (surface.map point)
  let tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ambientBasis, hnormal, hfirst, hsecond⟩ :=
    surface.exists_normal_adapted_basis data point (normal.value point)
      (normal.isUnitNormal point) tangentBasis
  have hagreesField : (fun other => field (surface.map other)) =ᶠ[𝓝 point] normal.value := hagrees
  have hconnection (vector : SurfaceTangent point) :
      connection (surface.differential point vector) =
        surface.differential point (normal.shapeOperator point vector) := by
    change data.connection field (surface.map point) (surface.differential point vector) = _
    have hextension : (fun other => normal.extension point (surface.map other))
        =ᶠ[𝓝 point] normal.value := normal.extension_agrees point
    have h := surface.connection_eq_on_tangent_of_eventuallyEq_on_surface data point hfield
      ((normal.extension_smooth point).mdifferentiableAt (by simp))
      (hagreesField.trans hextension.symm) vector
    exact h.trans (normal.shapeOperator_weingarten point vector).symm
  have hnormalTerm : inner ℝ (normal.value point)
      (connection (connection (normal.value point))) = 0 := by
    change data.metric.inner (surface.map point) (normal.value point)
      (data.connection field (surface.map point) (connection (normal.value point))) = 0
    rw [← hagrees.self_of_nhds]
    exact data.unitField_connection_orthogonal hfield hunit _
  have hshapeSymmetric : (normal.shapeOperator point).IsSymmetric := by
    intro first second
    change surface.inducedMetric data point (normal.shapeOperator point first) second =
      surface.inducedMetric data point first (normal.shapeOperator point second)
    rw [normal.shapeOperator_pairing, surface.inducedMetric_symmetric,
      normal.shapeOperator_pairing, normal.secondFundamentalForm_symmetric chart hpoint]
  have hnorm : MetricContraction.normSq (normal.secondFundamentalForm point) =
      LinearMap.trace ℝ (SurfaceTangent point)
        ((normal.shapeOperator point).comp (normal.shapeOperator point)).toLinearMap := by
    rw [MetricContraction.normSq, normal.raiseIndex_secondFundamentalForm,
      hshapeSymmetric.clm_adjoint_eq]
  rw [hnorm, LinearMap.trace_eq_sum_inner _ ambientBasis,
    LinearMap.trace_eq_sum_inner _ tangentBasis]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hnormal, hfirst, hsecond]
  rw [hnormalTerm, hconnection, hconnection, hconnection, hconnection]
  change 0 + surface.inducedMetric data point (tangentBasis 0)
      (normal.shapeOperator point (normal.shapeOperator point (tangentBasis 0))) +
    surface.inducedMetric data point (tangentBasis 1)
      (normal.shapeOperator point (normal.shapeOperator point (tangentBasis 1))) = _
  change 0 + surface.inducedMetric data point (tangentBasis 0)
      (normal.shapeOperator point (normal.shapeOperator point (tangentBasis 0))) +
    surface.inducedMetric data point (tangentBasis 1)
      (normal.shapeOperator point (normal.shapeOperator point (tangentBasis 1))) =
    surface.inducedMetric data point (tangentBasis 0)
      (normal.shapeOperator point (normal.shapeOperator point (tangentBasis 0))) +
    surface.inducedMetric data point (tangentBasis 1)
      (normal.shapeOperator point (normal.shapeOperator point (tangentBasis 1)))
  ring


theorem divergence_tangent_extension (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (field : SurfaceVectorField S) (ambient : SpatialVectorField M)
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point)
    (hambient : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (ambient other)) (surface.map point))
    (hagrees : ∀ᶠ other in 𝓝 point,
      ambient (surface.map other) = surface.differential other (field other)) :
    data.vectorDivergence ambient (surface.map point) =
      surface.surfaceDivergence data field point +
        data.metric.inner (surface.map point) (normal.value point)
          (data.connection ambient (surface.map point) (normal.value point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ambientBasis, hnormal, hfirst, hsecond⟩ :=
    surface.exists_normal_adapted_basis data point (normal.value point)
      (normal.isUnitNormal point) tangentBasis
  have hterm (vector : SurfaceTangent point) :
      data.metric.inner (surface.map point) (surface.differential point vector)
          (data.connection ambient (surface.map point) (surface.differential point vector)) =
        surface.inducedMetric data point (surface.surfaceConnection data field point vector) vector := by
    let direction := FiberBundle.extend SurfacePoint vector
    have hdirection := FiberBundle.contMDiffAt_extend (𝓡 2) SurfacePoint vector (k := ∞)
    obtain ⟨ambientDirection, hambientDirection, hdirectionEqual⟩ :=
      surface.exists_smooth_tangent_extension point direction hdirection
    have hprojected := surface.surfaceConnection_eq_tangentAdjoint data chart hpoint
      direction field ambientDirection ambient
      (hdirection.of_le (by simp)) (hfield.of_le (by simp))
      (hambientDirection.of_le (by simp)) (hambient.of_le (by simp)) hdirectionEqual hagrees
    have hvalue : ambientDirection (surface.map point) = surface.differential point vector := by
      simpa only [direction, FiberBundle.extend_apply_self] using hdirectionEqual.self_of_nhds
    simp only [direction, FiberBundle.extend_apply_self] at hprojected
    rw [hvalue] at hprojected
    rw [hprojected, surface.tangentAdjoint_pairing, data.metric.symm]
  rw [SmoothInitialData.vectorDivergence, LinearMap.trace_eq_sum_inner _ ambientBasis,
    surface.surfaceDivergence_eq_sum data field point tangentBasis]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, ContinuousLinearMap.coe_coe,
    hnormal, hfirst, hsecond]
  change data.metric.inner (surface.map point) (normal.value point)
      (data.connection ambient (surface.map point) (normal.value point)) +
    data.metric.inner (surface.map point) (surface.differential point (tangentBasis 0))
      (data.connection ambient (surface.map point) (surface.differential point (tangentBasis 0))) +
    data.metric.inner (surface.map point) (surface.differential point (tangentBasis 1))
      (data.connection ambient (surface.map point) (surface.differential point (tangentBasis 1))) = _
  rw [hterm, hterm]
  ring

theorem acceleration_divergence (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) (ambientNormal : SpatialVectorField M)
    (hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (ambientNormal other)) (surface.map point))
    (hagrees : ∀ᶠ other in 𝓝 point, ambientNormal (surface.map other) = normal.value other)
    (hunit : ∀ᶠ other in 𝓝 (surface.map point),
      data.metric.inner other (ambientNormal other) (ambientNormal other) = 1)
    (acceleration : SurfaceVectorField S)
    (hacceleration : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (acceleration other)) point)
    (haccelerationEqual : ∀ᶠ other in 𝓝 point,
      data.covariantDerivative ambientNormal ambientNormal (surface.map other) =
        surface.differential other (acceleration other)) :
    data.vectorDivergence (data.covariantDerivative ambientNormal ambientNormal) (surface.map point) =
      surface.surfaceDivergence data acceleration point -
        surface.inducedMetric data point (acceleration point) (acceleration point) := by
  let ambientAcceleration := data.covariantDerivative ambientNormal ambientNormal
  have haccelerationSmooth := data.connection_apply_smooth hnormal hnormal
  have hzero : (fun other => data.metric.inner other (ambientNormal other) (ambientAcceleration other))
      =ᶠ[𝓝 (surface.map point)] (fun _ => (0 : ℝ)) := by
    have hnormalNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (2 : ℕ∞ω) ≠ ∞)).mp
      (hnormal.of_le (by simp))
    filter_upwards [hnormalNear, hunit.eventually_nhds] with other hsmooth hunitOther
    exact data.unitField_connection_orthogonal (hsmooth.mdifferentiableAt (by simp)) hunitOther _
  have hzeroDerivative := congrArg
    (fun derivative : SpatialTangent (surface.map point) →L[ℝ] ℝ =>
      derivative (normal.value point))
      (scalar_mvfderiv_eq_of_eventuallyEq hzero)
  rw [mvfderiv_const, ContinuousLinearMap.zero_apply] at hzeroDerivative
  have hmetric := data.connection_metricDerivative_zero (normal.value point)
    (hnormal.mdifferentiableAt (by simp)) (haccelerationSmooth.mdifferentiableAt (by simp))
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetric
  change mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (ambientNormal other) (ambientAcceleration other))
      (surface.map point) (normal.value point) -
    data.metric.inner (surface.map point)
      (data.connection ambientNormal (surface.map point) (normal.value point))
      (ambientAcceleration (surface.map point)) -
    data.metric.inner (surface.map point) (ambientNormal (surface.map point))
      (data.connection ambientAcceleration (surface.map point) (normal.value point)) = 0
    at hmetric
  rw [hzeroDerivative, hagrees.self_of_nhds] at hmetric
  have haccelerationValue : ambientAcceleration (surface.map point) =
      surface.differential point (acceleration point) := haccelerationEqual.self_of_nhds
  have hnormalDerivative : data.connection ambientNormal (surface.map point) (normal.value point) =
      ambientAcceleration (surface.map point) := by
    rw [← hagrees.self_of_nhds]
    rfl
  rw [hnormalDerivative, haccelerationValue] at hmetric
  have hdivergence := normal.divergence_tangent_extension chart hpoint acceleration
    ambientAcceleration hacceleration haccelerationSmooth haccelerationEqual
  change 0 - data.metric.inner (surface.map point)
        (surface.differential point (acceleration point)) (surface.differential point (acceleration point)) -
      data.metric.inner (surface.map point) (normal.value point)
        (data.connection ambientAcceleration (surface.map point) (normal.value point)) = 0
    at hmetric
  change data.vectorDivergence ambientAcceleration (surface.map point) = _
  change data.vectorDivergence ambientAcceleration (surface.map point) =
    surface.surfaceDivergence data acceleration point + _ at hdivergence
  change data.vectorDivergence ambientAcceleration (surface.map point) =
    surface.surfaceDivergence data acceleration point -
      data.metric.inner (surface.map point) (surface.differential point (acceleration point))
        (surface.differential point (acceleration point))
  linarith


theorem meanCurvature_riccati (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) (ambientNormal : SpatialVectorField M)
    (hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (ambientNormal other)) (surface.map point))
    (hagrees : ∀ᶠ other in 𝓝 point, ambientNormal (surface.map other) = normal.value other)
    (hunit : ∀ᶠ other in 𝓝 (surface.map point),
      data.metric.inner other (ambientNormal other) (ambientNormal other) = 1)
    (acceleration : SurfaceVectorField S)
    (hacceleration : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (acceleration other)) point)
    (haccelerationEqual : ∀ᶠ other in 𝓝 point,
      data.covariantDerivative ambientNormal ambientNormal (surface.map other) =
        surface.differential other (acceleration other)) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    mvfderiv (I := 𝓡∂ 3) (data.vectorDivergence ambientNormal)
        (surface.map point) (normal.value point) =
      surface.surfaceDivergence data acceleration point -
        surface.inducedMetric data point (acceleration point) (acceleration point) -
        MetricContraction.normSq (normal.secondFundamentalForm point) -
        data.ricciValue (surface.map point) (normal.value point) (normal.value point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have h := data.vectorDivergence_derivative_self hnormal
  rw [hagrees.self_of_nhds,
    normal.squaredConnection_trace chart hpoint ambientNormal
      (hnormal.mdifferentiableAt (by simp)) hagrees hunit,
    normal.acceleration_divergence chart hpoint ambientNormal hnormal hagrees hunit
      acceleration hacceleration haccelerationEqual] at h
  exact h


theorem regularLevel_acceleration_smooth (normal : surface.UnitNormalField data)
    {function : M → ℝ} {point : S}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other
        ((data.tangentNorm (surface.map other) (data.gradient function (surface.map other)))⁻¹ •
          surface.surfaceGradient data
            ((fun x => data.tangentNorm x (data.gradient function x)) ∘ surface.map) other)) point := by
  have hmagnitude := (data.gradientNorm_smoothAt (hfunction (surface.map point)) hregular).comp
    point surface.smoothEmbedding.contMDiff.contMDiffAt
  exact (hmagnitude.inv₀ (data.gradient_norm_pos hregular).ne').smul_section
    (surface.surfaceGradient_smoothAt data hmagnitude)

theorem regularLevel_meanCurvature_riccati (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) {function : M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    let magnitude : S → ℝ := fun other =>
      data.tangentNorm (surface.map other) (data.gradient function (surface.map other))
    let acceleration : SurfaceVectorField S := fun other =>
      (magnitude other)⁻¹ • surface.surfaceGradient data magnitude other
    mvfderiv (I := 𝓡∂ 3) (data.levelMeanCurvature function)
        (surface.map point) (normal.value point) =
      surface.surfaceDivergence data acceleration point -
        surface.inducedMetric data point (acceleration point) (acceleration point) -
        MetricContraction.normSq (normal.secondFundamentalForm point) -
        data.ricciValue (surface.map point) (normal.value point) (normal.value point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let magnitude : M → ℝ := fun other => data.tangentNorm other (data.gradient function other)
  let acceleration : SurfaceVectorField S := fun other =>
    (magnitude (surface.map other))⁻¹ •
      surface.surfaceGradient data (magnitude ∘ surface.map) other
  have hmagnitude := data.gradientNorm_smoothAt (hfunction (surface.map point)) hregular
  have hregularNear : ∀ᶠ other in 𝓝 (surface.map point),
      mvfderiv (I := 𝓡∂ 3) function other ≠ 0 := by
    filter_upwards [hmagnitude.continuousAt.eventually_ne (data.gradient_norm_pos hregular).ne']
      with other hnorm
    intro hzero
    have hgradient := (data.gradient_eq_zero_iff function other).mpr hzero
    exact hnorm (by rw [hgradient, data.tangentNorm_zero])
  have hunit : ∀ᶠ other in 𝓝 (surface.map point), data.metric.inner other
      (data.unitGradient function other) (data.unitGradient function other) = 1 :=
    hregularNear.mono fun other hother => data.unitGradient_unit hother
  have hnormal := data.unitGradient_smooth (hfunction (surface.map point)) hregular
  have hacceleration := normal.regularLevel_acceleration_smooth hfunction hregular
  have hsourceNear := (surface.smoothEmbedding.contMDiff.continuous.continuousAt).eventually
    (chart.chart.open_source.mem_nhds hpoint)
  have hregularSurface := (surface.smoothEmbedding.contMDiff.continuous.continuousAt).eventually
    hregularNear
  have haccelerationEqual : ∀ᶠ other in 𝓝 point,
      data.covariantDerivative (data.unitGradient function) (data.unitGradient function)
          (surface.map other) = surface.differential other (acceleration other) := by
    filter_upwards [hsourceNear, hregularSurface, hagrees] with other hsource hreg hnormalValue
    change data.connection (data.unitGradient function) (surface.map other)
      (data.unitGradient function (surface.map other)) = _
    rw [hnormalValue]
    have h := normal.acceleration_eq_surfaceGradient chart hsource
      (hfunction (surface.map other)) hreg hnormalValue
    simpa only [acceleration, magnitude, map_smul] using h
  have h := normal.meanCurvature_riccati chart hpoint (data.unitGradient function) hnormal
    hagrees hunit acceleration hacceleration haccelerationEqual
  have hequal : data.vectorDivergence (data.unitGradient function) =ᶠ[𝓝 (surface.map point)]
      data.levelMeanCurvature function := by
    filter_upwards [hregularNear] with other hreg
    exact data.vectorDivergence_unitGradient (hfunction other) hreg
  have hderivative := congrArg
    (fun derivative : SpatialTangent (surface.map point) →L[ℝ] ℝ => derivative (normal.value point))
    (scalar_mvfderiv_eq_of_eventuallyEq hequal)
  rw [hderivative] at h
  exact h

end EmbeddedSurface.UnitNormalField

end

end JSPPenrose
