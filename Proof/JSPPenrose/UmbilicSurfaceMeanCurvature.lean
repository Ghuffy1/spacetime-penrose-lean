module

public import JSPPenrose.SurfaceNormalField

/-!
An actual unit normal whose tangential second fundamental form is a
scalar multiple of the induced metric has the corresponding mean
curvature. The proof uses the orthogonal tangent projection and trace.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem meanCurvature_eq_twice_umbilic (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (point : S)
    (hnormal : surface.IsUnitNormalField data normal) (coefficient : ℝ)
    (hshape : ∀ first second : SurfaceTangent point,
      data.metric.inner (surface.map point)
        (data.connection normal (surface.map point) (surface.differential point first))
        (surface.differential point second) =
          coefficient * surface.inducedMetric data point first second) :
    surface.meanCurvature data normal point = 2 * coefficient := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let pointM := surface.map point
  let unit := normal pointM
  let operator := data.connection normal pointM
  let projection := MetricContraction.normalProjection unit
  have hunit : inner ℝ unit unit = 1 := (hnormal.2 point).1
  have hnormalDerivative (direction : SurfaceTangent point) :
      inner ℝ unit (operator (surface.differential point direction)) = 0 := by
    have hnormalSmooth := hnormal.1.mdifferentiableAt (by simp) (x := pointM)
    have hmetric := data.metric.contMDiff.mdifferentiableAt (by simp) (x := pointM)
    have hscalar := SmoothInitialData.tensorEvaluation_mdifferentiableAt hmetric hnormalSmooth hnormalSmooth
    have hconstant : (fun other : S => data.metric.inner (surface.map other)
        (normal (surface.map other)) (normal (surface.map other))) = fun _ => (1 : ℝ) := by
      funext other
      exact (hnormal.2 other).1
    have hchain := mvfderiv_comp_apply point hscalar
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp)) direction
    change mvfderiv (I := 𝓡 2)
      (fun other : S => data.metric.inner (surface.map other)
        (normal (surface.map other)) (normal (surface.map other))) point direction =
      mvfderiv (I := 𝓡∂ 3) (fun other => data.metric.inner other (normal other) (normal other))
        pointM (surface.differential point direction) at hchain
    rw [hconstant, mvfderiv_const] at hchain
    have hmetricDerivative := data.connection_metricDerivative_zero
      (surface.differential point direction) hnormalSmooth hnormalSmooth
    unfold SmoothInitialData.tensorDerivativeOnFields at hmetricDerivative
    change 0 = mvfderiv (I := 𝓡∂ 3)
      (fun other => data.metric.inner other (normal other) (normal other)) pointM
      (surface.differential point direction) at hchain
    rw [← hchain] at hmetricDerivative
    change 0 - inner ℝ (operator (surface.differential point direction)) unit -
      inner ℝ unit (operator (surface.differential point direction)) = 0 at hmetricDerivative
    rw [real_inner_comm unit (operator (surface.differential point direction))] at hmetricDerivative
    linarith only [hmetricDerivative]
  have hnormalProjection : ∀ vector,
      operator (projection vector) = coefficient • projection vector := by
    intro vector
    have htangent : projection vector ∈ surface.tangentPlane point := by
      rw [surface.tangentPlane_eq_normalKernel data point (hnormal.2 point)]
      exact MetricContraction.inner_normalProjection hunit vector
    obtain ⟨direction, hdirection⟩ := htangent
    have hequal : operator (surface.differential point direction) =
        coefficient • surface.differential point direction := by
      let difference := operator (surface.differential point direction) -
        coefficient • surface.differential point direction
      have hdifferenceNormal : inner ℝ unit difference = 0 := by
        change inner ℝ unit (operator (surface.differential point direction) -
          coefficient • surface.differential point direction) = 0
        have horthogonal : inner ℝ unit (surface.differential point direction) = 0 :=
          (hnormal.2 point).2 direction
        rw [inner_sub_right, inner_smul_right, hnormalDerivative,
          horthogonal, mul_zero, sub_self]
      have hdifferenceTangent : difference ∈ surface.tangentPlane point := by
        rw [surface.tangentPlane_eq_normalKernel data point (hnormal.2 point)]
        exact hdifferenceNormal
      obtain ⟨test, htest⟩ := hdifferenceTangent
      have hzero : inner ℝ difference difference = 0 := by
        nth_rw 2 [← htest]
        change inner ℝ (operator (surface.differential point direction) -
          coefficient • surface.differential point direction) (surface.differential point test) = 0
        rw [inner_sub_left, real_inner_smul_left]
        change data.metric.inner pointM
          (data.connection normal pointM (surface.differential point direction))
          (surface.differential point test) -
          coefficient * surface.inducedMetric data point direction test = 0
        rw [hshape, sub_self]
      have hdifferenceZero : difference = 0 := (inner_self_eq_zero).mp hzero
      exact sub_eq_zero.mp hdifferenceZero
    rw [← hdirection]
    exact hequal
  have hoperator : operator.comp projection = coefficient • projection := by
    ext vector
    exact hnormalProjection vector
  have hprojectionTrace : LinearMap.trace ℝ (SpatialTangent pointM) projection.toLinearMap = 2 := by
    have htrace := MetricContraction.tangentialOperatorTrace_eq
      (ContinuousLinearMap.id ℝ (SpatialTangent pointM)) unit
    change LinearMap.trace ℝ (SpatialTangent pointM) projection.toLinearMap =
      LinearMap.trace ℝ (SpatialTangent pointM) (LinearMap.id) - inner ℝ unit unit at htrace
    rw [LinearMap.trace_id, hunit] at htrace
    change LinearMap.trace ℝ (SpatialTangent pointM) projection.toLinearMap =
      (Module.finrank ℝ SpatialPoint : ℝ) - 1 at htrace
    norm_num [SpatialPoint] at htrace
    exact htrace
  change MetricContraction.tangentialOperatorTrace operator unit = _
  unfold MetricContraction.tangentialOperatorTrace
  rw [hoperator]
  change LinearMap.trace ℝ (SpatialTangent pointM) (coefficient • projection.toLinearMap) = _
  rw [map_smul, smul_eq_mul, hprojectionTrace]
  ring

end

end JSPPenrose.EmbeddedSurface
