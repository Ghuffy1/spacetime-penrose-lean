module

public import JSPPenrose.MomentumTraceReversal
public import JSPPenrose.SurfaceNormalField

/-!
The normal row of the trace-reversed initial-data tensor depends on the
tangential trace and the mixed tensor covector. Its normal-normal value
is independent of the original tensor's normal-normal component.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem UnitNormalField.traceReversed_normal_normal
    (normal : surface.UnitNormalField data) (point : S) :
    data.traceReversedData.secondFundamentalForm (surface.map point)
      (normal.value point) (normal.value point) =
      -surface.tangentialTrace data point (normal.value point) := by
  rw [data.traceReversedData_apply, (normal.isUnitNormal point).1,
    surface.tangentialTrace_eq]
  ring

theorem UnitNormalField.traceReversed_normal_tangent
    (normal : surface.UnitNormalField data) (point : S) (tangent : SurfaceTangent point) :
    data.traceReversedData.secondFundamentalForm (surface.map point)
      (normal.value point) (surface.differential point tangent) =
      data.secondFundamentalForm (surface.map point)
        (normal.value point) (surface.differential point tangent) := by
  rw [data.traceReversedData_apply, (normal.isUnitNormal point).2 tangent, mul_zero, sub_zero]

theorem UnitNormalField.traceReversed_normal_row
    (normal : surface.UnitNormalField data) (point : S)
    (coefficient : ℝ) (tangent : SurfaceTangent point) :
    data.traceReversedData.secondFundamentalForm (surface.map point)
      (normal.value point) (coefficient • normal.value point + surface.differential point tangent) =
      -coefficient * surface.tangentialTrace data point (normal.value point) +
        data.secondFundamentalForm (surface.map point)
          (normal.value point) (surface.differential point tangent) := by
  rw [map_add, map_smul, smul_eq_mul, normal.traceReversed_normal_normal,
    normal.traceReversed_normal_tangent]
  ring

end

end JSPPenrose.EmbeddedSurface
