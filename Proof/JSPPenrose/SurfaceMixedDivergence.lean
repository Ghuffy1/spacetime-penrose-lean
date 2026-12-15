module

public import JSPPenrose.SurfaceExtrinsicRegularity

/-!
The surface divergence of the mixed normal-tangent initial-data tensor.
The derivative is computed with the actual induced Levi-Civita connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem mixedTensorCovariantDerivative (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (first second : SurfaceTangent point) :
    surface.inducedMetric data point
      (surface.surfaceConnection data normal.mixedTensorVector point first) second =
      data.secondFundamentalDerivative (surface.map point) (surface.differential point first)
        (normal.value point) (surface.differential point second) +
      data.secondFundamentalForm (surface.map point)
        (surface.differential point (normal.shapeOperator point first))
        (surface.differential point second) -
      normal.secondFundamentalForm point first second * normal.normalTensorValue point := by
  let firstField := extend SurfacePoint first
  let secondField := extend SurfacePoint second
  have hfirst := contMDiffAt_extend (𝓡 2) SurfacePoint first (k := ∞)
  have hsecond := contMDiffAt_extend (𝓡 2) SurfacePoint second (k := ∞)
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point firstField hfirst
  obtain ⟨ambientSecond, hambientSecond, hsecondEqual⟩ :=
    surface.exists_smooth_tangent_extension point secondField hsecond
  let ambientNormal := normal.extension point
  have hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientNormal x)) (surface.map point) :=
    normal.extension_smooth point
  have hfirstValue : ambientFirst (surface.map point) = surface.differential point first := by
    simpa only [firstField, extend_apply_self] using hfirstEqual.self_of_nhds
  have hsecondValue : ambientSecond (surface.map point) = surface.differential point second := by
    simpa only [secondField, extend_apply_self] using hsecondEqual.self_of_nhds
  have hnormalValue : ambientNormal (surface.map point) = normal.value point := normal.extension_value point
  have hscalar := SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    hnormal hambientSecond
  have hscalarDerivative := surface.scalarDerivative_of_tangent_extension
    (hscalar.mdifferentiableAt (by simp)) firstField ambientFirst hfirstEqual.self_of_nhds
  have hscalarEqual : ((fun x => data.secondFundamentalForm x (ambientNormal x) (ambientSecond x))
      ∘ surface.map) =ᶠ[𝓝 point]
        (fun other => surface.inducedMetric data other (normal.mixedTensorVector other) (secondField other)) := by
    filter_upwards [normal.extension_agrees point, hsecondEqual] with other hnormalOther hsecondOther
    change data.secondFundamentalForm (surface.map other)
      (normal.extension point (surface.map other)) (ambientSecond (surface.map other)) = _
    rw [hnormalOther, hsecondOther, normal.mixedTensorVector_pairing]
  have hderivativeEqual := congrArg
    (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative first)
    (hscalarEqual.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))
  have hderivativeScalar :
      mvfderiv (I := 𝓡 2)
        ((fun x => data.secondFundamentalForm x (ambientNormal x) (ambientSecond x)) ∘ surface.map)
        point first =
      mvfderiv (I := 𝓡 2)
        (fun other => surface.inducedMetric data other (normal.mixedTensorVector other) (secondField other))
        point first := by
    convert hderivativeEqual using 1 <;> rfl
  have hsurfaceMetric := surface.surfaceConnection_metricDerivative data first
    (normal.mixedTensorVector_smooth.contMDiffAt.mdifferentiableAt (by simp))
    (hsecond.mdifferentiableAt (by simp))
  have htensorDerivative := data.secondFundamentalDerivative_apply
    (surface.differential point first) (hnormal.mdifferentiableAt (by simp))
    (hambientSecond.mdifferentiableAt (by simp))
  have hgauss := normal.ambientConnection_eq_tangent_sub_normal chart hpoint
    firstField secondField ambientFirst ambientSecond
    (hfirst.of_le (by simp)) (hsecond.of_le (by simp))
    (hambientFirst.of_le (by simp)) (hambientSecond.of_le (by simp)) hfirstEqual hsecondEqual
  simp only [firstField, secondField, extend_apply_self] at hgauss hsurfaceMetric hscalarDerivative
  rw [hfirstValue] at hgauss
  rw [hnormalValue, hsecondValue] at htensorDerivative
  unfold SmoothInitialData.tensorDerivativeOnFields at htensorDerivative
  have hnormalDerivative : data.connection ambientNormal (surface.map point)
      (surface.differential point first) =
      surface.differential point (normal.shapeOperator point first) :=
    (normal.shapeOperator_weingarten point first).symm
  rw [hnormalDerivative, hnormalValue, hgauss] at htensorDerivative
  rw [hsecondValue] at htensorDerivative
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at htensorDerivative
  rw [← hscalarDerivative] at hderivativeScalar
  rw [hfirstValue] at hderivativeScalar
  rw [← hderivativeScalar, normal.mixedTensorVector_pairing] at hsurfaceMetric
  change data.secondFundamentalDerivative (surface.map point) (surface.differential point first)
      (normal.value point) (surface.differential point second) =
    mvfderiv (I := 𝓡∂ 3)
      (fun x => data.secondFundamentalForm x (ambientNormal x) (ambientSecond x))
      (surface.map point) (surface.differential point first) -
      data.secondFundamentalForm (surface.map point)
        (surface.differential point (normal.shapeOperator point first))
        (surface.differential point second) -
      (data.secondFundamentalForm (surface.map point) (normal.value point)
        (surface.differential point (surface.surfaceConnection data
          (extend SurfacePoint second) point first)) -
        normal.secondFundamentalForm point first second * normal.normalTensorValue point)
    at htensorDerivative
  linarith

theorem mixedTensor_divergence (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point),
      surface.surfaceDivergence data normal.mixedTensorVector point =
        (∑ i, data.secondFundamentalDerivative (surface.map point)
          (surface.differential point (basis i)) (normal.value point)
          (surface.differential point (basis i))) +
        normal.secondFundamentalContraction point -
        normal.meanCurvature point * normal.normalTensorValue point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  rw [surface.surfaceDivergence_eq_sum data _ point basis]
  simp_rw [normal.mixedTensorCovariantDerivative chart hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← normal.meanCurvature_eq_secondFundamentalForm_sum point basis]
  congr 1
  have hcontraction : normal.secondFundamentalContraction point =
      ∑ i, surface.inducedTensor data point (normal.shapeOperator point (basis i)) (basis i) := by
    rw [secondFundamentalContraction, LinearMap.trace_eq_sum_inner _ basis]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (basis i)
      (MetricContraction.raiseIndex (surface.inducedTensor data point)
        (normal.shapeOperator point (basis i))) = _
    rw [real_inner_comm, MetricContraction.raiseIndex_inner]
  rw [hcontraction]
  rfl

theorem normalDerivative_trace_initialTensor (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) :
    mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm)
        (surface.map point) (normal.value point) -
      data.secondFundamentalDerivative (surface.map point) (normal.value point)
        (normal.value point) (normal.value point) =
      surface.surfaceDivergence data normal.mixedTensorVector point -
        normal.secondFundamentalContraction point +
        normal.meanCurvature point * normal.normalTensorValue point -
        data.momentumCovector (surface.map point) (normal.value point) := by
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
  have hdivergence := data.intrinsicDivergence_eq_sum (surface.map point) ambientBasis (normal.value point)
  simp only [Fin.sum_univ_three] at hdivergence
  rw [hnormal, hfirst, hsecond] at hdivergence
  have hsymmetry (direction vector : SpatialTangent (surface.map point)) :
      data.secondFundamentalDerivative (surface.map point) direction vector (normal.value point) =
        data.secondFundamentalDerivative (surface.map point) direction (normal.value point) vector := by
    exact data.secondFundamentalDerivative_symmetric (surface.map point) direction vector (normal.value point)
  rw [hsymmetry (surface.differential point (tangentBasis 0))
      (surface.differential point (tangentBasis 0)),
    hsymmetry (surface.differential point (tangentBasis 1))
      (surface.differential point (tangentBasis 1))] at hdivergence
  have hsurface := normal.mixedTensor_divergence chart hpoint tangentBasis
  simp only [Fin.sum_univ_two] at hsurface
  rw [SmoothInitialData.momentumCovector_apply]
  linarith

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
