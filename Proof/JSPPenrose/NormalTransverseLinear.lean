module

public import JSPPenrose.SurfaceSecondFundamentalForm

/-!
The tangent differential together with a nonzero normal speed is an
actual linear isomorphism from the surface tangent and one time direction
to the ambient tangent space. The inverse is explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def transverseLinearEquiv (normal : surface.UnitNormalField data) (point : S)
    (speed : ℝ) (hspeed : speed ≠ 0) :
    (ℝ × SurfaceTangent point) ≃L[ℝ] SpatialTangent (surface.map point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let forward : (ℝ × SurfaceTangent point) →L[ℝ] SpatialTangent (surface.map point) :=
    (ContinuousLinearMap.fst ℝ ℝ (SurfaceTangent point)).smulRight (speed • normal.value point) +
      (surface.differential point).comp (ContinuousLinearMap.snd ℝ ℝ (SurfaceTangent point))
  let backward : SpatialTangent (surface.map point) →L[ℝ] (ℝ × SurfaceTangent point) :=
    ((speed⁻¹ : ℝ) • data.metric.inner (surface.map point) (normal.value point)).prod
      (surface.tangentAdjoint data point)
  apply ContinuousLinearEquiv.equivOfInverse forward backward
  · intro pair
    apply Prod.ext
    · change speed⁻¹ * data.metric.inner (surface.map point) (normal.value point)
        (pair.1 • (speed • normal.value point) + surface.differential point pair.2) = pair.1
      rw [map_add, map_smul, map_smul, (normal.isUnitNormal point).1,
        (normal.isUnitNormal point).2 pair.2]
      change speed⁻¹ * (pair.1 * (speed * 1) + 0) = pair.1
      field_simp [hspeed]
      simp only [add_zero]
    · change surface.tangentAdjoint data point
        (pair.1 • (speed • normal.value point) + surface.differential point pair.2) = pair.2
      rw [map_add, map_smul, map_smul,
        surface.tangentAdjoint_normal data point (normal.isUnitNormal point),
        surface.tangentAdjoint_differential, smul_zero, smul_zero, zero_add]
  · intro vector
    change (speed⁻¹ * data.metric.inner (surface.map point) (normal.value point) vector) •
        (speed • normal.value point) +
        surface.differential point (surface.tangentAdjoint data point vector) = vector
    rw [show surface.differential point (surface.tangentAdjoint data point vector) =
        MetricContraction.normalProjection (normal.value point) vector from
      congrArg (fun linear => linear vector)
        (surface.differential_tangentAdjoint data point (normal.isUnitNormal point)),
      MetricContraction.normalProjection_apply]
    change (speed⁻¹ * data.metric.inner (surface.map point) (normal.value point) vector) •
        (speed • normal.value point) +
        (vector - data.metric.inner (surface.map point) (normal.value point) vector • normal.value point) = vector
    rw [smul_smul]
    have hscalar : (speed⁻¹ * data.metric.inner (surface.map point) (normal.value point) vector) * speed =
        data.metric.inner (surface.map point) (normal.value point) vector := by
      field_simp [hspeed]
    rw [hscalar]
    abel

theorem isInvertible_transverse_differential (normal : surface.UnitNormalField data)
    (point : S) (speed : ℝ) (hspeed : speed ≠ 0)
    (derivative : (ℝ × SurfaceTangent point) →L[ℝ] SpatialTangent (surface.map point))
    (htime : derivative (1, 0) = speed • normal.value point)
    (hspace : ∀ vector, derivative (0, vector) = surface.differential point vector) :
    derivative.IsInvertible := by
  refine ⟨normal.transverseLinearEquiv point speed hspeed, ?_⟩
  apply ContinuousLinearMap.ext
  intro pair
  have hsplit : pair = pair.1 • ((1 : ℝ), (0 : SurfaceTangent point)) + (0, pair.2) := by
    apply Prod.ext <;> simp
  conv_rhs => rw [hsplit, map_add, map_smul, htime, hspace]
  rfl

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
