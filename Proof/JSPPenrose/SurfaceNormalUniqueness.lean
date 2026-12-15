module

public import JSPPenrose.SurfaceNormalField

/-!
At a point of an embedded surface, two unit normals with nonnegative
metric pairing have the same orientation and coincide.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem unitNormal_eq_of_nonneg_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S)
    {first second : SpatialTangent (surface.map point)}
    (hfirst : surface.IsUnitNormalAt data point first)
    (hsecond : surface.IsUnitNormalAt data point second)
    (hpairing : 0 ≤ data.metric.inner (surface.map point) first second) : first = second := by
  let coefficient := data.metric.inner (surface.map point) first second
  let residual := second - coefficient • first
  have hfirstResidual : data.metric.inner (surface.map point) first residual = 0 := by
    dsimp [residual, coefficient]
    rw [map_sub, map_smul, hfirst.1, smul_eq_mul, mul_one, sub_self]
  have hresidualTangent : residual ∈ surface.tangentPlane point := by
    rw [surface.tangentPlane_eq_normalKernel data point hfirst]
    exact hfirstResidual
  obtain ⟨vector, hvector⟩ := hresidualTangent
  have hsecondResidual : data.metric.inner (surface.map point) second residual = 0 := by
    rw [← hvector]
    exact hsecond.2 vector
  have hresidualSquare : data.metric.inner (surface.map point) residual residual = 0 := by
    calc
      data.metric.inner (surface.map point) residual residual =
          data.metric.inner (surface.map point) second residual -
            coefficient * data.metric.inner (surface.map point) first residual := by
        change data.metric.inner (surface.map point) (second - coefficient • first) residual = _
        simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
      _ = 0 := by rw [hsecondResidual, hfirstResidual, mul_zero, sub_self]
  have hresidualZero : residual = 0 := by
    by_contra hnonzero
    exact (data.metric.pos (surface.map point) residual hnonzero).ne' hresidualSquare
  have hmultiple : second = coefficient • first := sub_eq_zero.mp hresidualZero
  have hcoefficientSquare : coefficient * coefficient = 1 := by
    have hunit := hsecond.1
    rw [hmultiple] at hunit
    simpa only [map_smul, smul_apply, smul_eq_mul, hfirst.1, mul_one] using hunit
  have hcoefficient : coefficient = 1 := by
    rcases mul_self_eq_one_iff.mp hcoefficientSquare with hpositive | hnegative
    · exact hpositive
    · change 0 ≤ coefficient at hpairing
      linarith
  simpa only [hcoefficient, one_smul] using hmultiple.symm

end

end JSPPenrose.EmbeddedSurface
