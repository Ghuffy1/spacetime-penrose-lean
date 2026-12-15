module

public import JSPPenrose.SurfaceExpansion

/-!
Tangential derivatives of an ambient field depend only on its restriction to
the embedded surface. In particular, the geometric expansions do not depend
on the chosen differentiable ambient extension of a surface normal.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem scalarDerivative_eq_of_eventuallyEq_on_surface (surface : EmbeddedSurface M S)
    {first second : M → ℝ} (point : S)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (surface.map point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (surface.map point))
    (hequal : ∀ᶠ p in 𝓝 point, first (surface.map p) = second (surface.map p))
    (vector : SurfaceTangent point) :
    mvfderiv (I := 𝓡∂ 3) first (surface.map point) (surface.differential point vector) =
      mvfderiv (I := 𝓡∂ 3) second (surface.map point) (surface.differential point vector) := by
  have hfunctions : first ∘ surface.map =ᶠ[𝓝 point] second ∘ surface.map := hequal
  have hmap : MDifferentiableAt (𝓡 2) (𝓡∂ 3) surface.map point :=
    surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp)
  have hmaps : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (first ∘ surface.map) point =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (second ∘ surface.map) point := hfunctions.mfderiv_eq
  have hderivative :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (first ∘ surface.map) point vector =
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (second ∘ surface.map) point vector :=
    congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative vector) hmaps
  rw [mfderiv_comp_apply point hfirst hmap, mfderiv_comp_apply point hsecond hmap] at hderivative
  exact hderivative

theorem connection_eq_on_tangent_of_eventuallyEq_on_surface (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : SpatialVectorField M} (point : S)
    (hfirst : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (first x)) (surface.map point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (second x)) (surface.map point))
    (hequal : ∀ᶠ p in 𝓝 point, first (surface.map p) = second (surface.map p))
    (vector : SurfaceTangent point) :
    data.connection first (surface.map point) (surface.differential point vector) =
      data.connection second (surface.map point) (surface.differential point vector) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro testVector
  let testField := extend SpatialPoint testVector
  have htest : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (testField x)) (surface.map point) :=
    mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint testVector
  have hmetric := data.metric.contMDiff.mdifferentiableAt (x := surface.map point) (by simp)
  have hscalarFirst := SmoothInitialData.tensorEvaluation_mdifferentiableAt hmetric hfirst htest
  have hscalarSecond := SmoothInitialData.tensorEvaluation_mdifferentiableAt hmetric hsecond htest
  have hscalar := surface.scalarDerivative_eq_of_eventuallyEq_on_surface point hscalarFirst hscalarSecond
    (hequal.mono fun p hp => by rw [hp]) vector
  have hcovFirst := data.connection_metricDerivative_zero
    (surface.differential point vector) hfirst htest
  have hcovSecond := data.connection_metricDerivative_zero
    (surface.differential point vector) hsecond htest
  unfold SmoothInitialData.tensorDerivativeOnFields at hcovFirst hcovSecond
  have htestValue : testField (surface.map point) = testVector := extend_apply_self _ _
  rw [htestValue] at hcovFirst hcovSecond
  rw [hequal.self_of_nhds] at hcovFirst
  change data.metric.inner (surface.map point)
      (data.connection first (surface.map point) (surface.differential point vector)) testVector =
    data.metric.inner (surface.map point)
      (data.connection second (surface.map point) (surface.differential point vector)) testVector
  linarith

theorem meanCurvature_eq_of_eventuallyEq_on_surface (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {first second : SpatialVectorField M} (point : S)
    (hfirst : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (first x)) (surface.map point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (second x)) (surface.map point))
    (hequal : ∀ᶠ p in 𝓝 point, first (surface.map p) = second (surface.map p))
    (hnormal : surface.IsUnitNormalAt data point (second (surface.map point))) :
    surface.meanCurvature data first point = surface.meanCurvature data second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hoperators : (data.connection first (surface.map point)).comp
        (MetricContraction.normalProjection (first (surface.map point))) =
      (data.connection second (surface.map point)).comp
        (MetricContraction.normalProjection (second (surface.map point))) := by
    ext vector
    change data.connection first (surface.map point)
        (MetricContraction.normalProjection (first (surface.map point)) vector) =
      data.connection second (surface.map point)
        (MetricContraction.normalProjection (second (surface.map point)) vector)
    rw [hequal.self_of_nhds]
    have htangent : MetricContraction.normalProjection (second (surface.map point)) vector ∈
        surface.tangentPlane point := by
      rw [surface.tangentPlane_eq_normalKernel data point hnormal]
      exact MetricContraction.inner_normalProjection hnormal.1 vector
    obtain ⟨tangentVector, htangentVector⟩ := htangent
    rw [← htangentVector]
    exact surface.connection_eq_on_tangent_of_eventuallyEq_on_surface data point
      hfirst hsecond hequal tangentVector
  unfold meanCurvature MetricContraction.tangentialOperatorTrace
  rw [hoperators]

theorem nullExpansion_eq_of_eventuallyEq_on_surface (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (sign : HorizonSign)
    {first second : SpatialVectorField M} (point : S)
    (hfirst : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (first x)) (surface.map point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (second x)) (surface.map point))
    (hequal : ∀ᶠ p in 𝓝 point, first (surface.map p) = second (surface.map p))
    (hnormal : surface.IsUnitNormalAt data point (second (surface.map point))) :
    surface.nullExpansion data sign first point = surface.nullExpansion data sign second point := by
  unfold nullExpansion
  rw [surface.meanCurvature_eq_of_eventuallyEq_on_surface data point hfirst hsecond hequal hnormal,
    hequal.self_of_nhds]

end

end JSPPenrose.EmbeddedSurface
