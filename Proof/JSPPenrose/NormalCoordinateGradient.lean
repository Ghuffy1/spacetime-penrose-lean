module

public import JSPPenrose.NormalTransverseLinear
public import JSPPenrose.ConformalData

/-!
A scalar coordinate that increases at unit rate along the prescribed
normal velocity has the corresponding inverse-speed gradient. The
identity is derived from its action on the actual tangent differential
and on the actual normal direction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem gradient_eq_inverse_speed_of_pairings (normal : surface.UnitNormalField data)
    (function : M → ℝ) (point : S) (speed : ℝ) (hspeed : speed ≠ 0)
    (htime : mvfderiv (I := 𝓡∂ 3) function (surface.map point)
      (speed • normal.value point) = 1)
    (htangent : ∀ vector : SurfaceTangent point,
      mvfderiv (I := 𝓡∂ 3) function (surface.map point)
        (surface.differential point vector) = 0) :
    data.gradient function (surface.map point) = speed⁻¹ • normal.value point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro vector
  obtain ⟨pair, hpair⟩ := (normal.transverseLinearEquiv point speed hspeed).surjective vector
  rw [← hpair]
  change data.metric.inner (surface.map point) (data.gradient function (surface.map point))
      (pair.1 • (speed • normal.value point) + surface.differential point pair.2) =
    data.metric.inner (surface.map point) (speed⁻¹ • normal.value point)
      (pair.1 • (speed • normal.value point) + surface.differential point pair.2)
  rw [data.gradient_pairing, map_add, map_smul, htime, htangent]
  simp only [map_smul, smul_apply, smul_eq_mul, map_add,
    (normal.isUnitNormal point).1, (normal.isUnitNormal point).2 pair.2]
  field_simp [hspeed]
  simp only [add_zero]

theorem coordinate_regular_of_normal_rate (normal : surface.UnitNormalField data)
    (function : M → ℝ) (point : S) (speed : ℝ)
    (htime : mvfderiv (I := 𝓡∂ 3) function (surface.map point)
      (speed • normal.value point) = 1) :
    mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0 := by
  intro hzero
  rw [hzero, ContinuousLinearMap.zero_apply] at htime
  exact zero_ne_one htime

theorem unitGradient_eq_of_positive_speed_pairings (normal : surface.UnitNormalField data)
    (function : M → ℝ) (point : S) (speed : ℝ) (hspeed : 0 < speed)
    (htime : mvfderiv (I := 𝓡∂ 3) function (surface.map point)
      (speed • normal.value point) = 1)
    (htangent : ∀ vector : SurfaceTangent point,
      mvfderiv (I := 𝓡∂ 3) function (surface.map point)
        (surface.differential point vector) = 0) :
    data.unitGradient function (surface.map point) = normal.value point := by
  have hgradient := normal.gradient_eq_inverse_speed_of_pairings
    function point speed hspeed.ne' htime htangent
  have hunitNorm : data.tangentNorm (surface.map point) (normal.value point) = 1 := by
    rw [SmoothInitialData.tangentNorm, (normal.isUnitNormal point).1, Real.sqrt_one]
  rw [SmoothInitialData.unitGradient, hgradient, data.tangentNorm_smul,
    hunitNorm, mul_one, abs_of_pos (inv_pos.mpr hspeed), inv_inv,
    smul_smul, mul_inv_cancel₀ hspeed.ne', one_smul]

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
