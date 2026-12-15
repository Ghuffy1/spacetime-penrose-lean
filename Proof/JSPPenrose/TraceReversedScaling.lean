module

public import JSPPenrose.ConstantTraceInitialData
public import JSPPenrose.MomentumTraceReversal

/-!
Constant scaling of the initial-data tensor scales its trace reversal.
This identifies both normal-row entries after the signed collar choice.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem traceReversed_affine_scale_apply (data : SmoothInitialData M) (scale : ℝ)
    (point : M) (first second : SpatialTangent point) :
    (data.affineSecondFundamental scale 0).traceReversedData.secondFundamentalForm point first second =
      scale * data.traceReversedData.secondFundamentalForm point first second := by
  rw [traceReversedData_apply, affineSecondFundamental_apply, affineSecondFundamental_trace,
    traceReversedData_apply]
  simp only [affineSecondFundamental_metric, mul_zero, add_zero]
  ring

theorem traceReversed_unit_normal_apply (data : SmoothInitialData M) (scale : ℝ)
    (point : M) (normal : SpatialTangent point)
    (hunit : data.metric.inner point normal normal = 1) :
    (data.affineSecondFundamental scale 0).traceReversedData.secondFundamentalForm point
      (-normal) (-normal) =
      -scale * (data.intrinsicTrace data.secondFundamentalForm point -
        data.secondFundamentalForm point normal normal) := by
  rw [traceReversed_affine_scale_apply]
  simp only [map_neg, neg_apply, neg_neg]
  rw [traceReversedData_apply, hunit, mul_one]
  ring

theorem traceReversed_orthogonal_normal_apply (data : SmoothInitialData M) (scale : ℝ)
    (point : M) (normal tangent : SpatialTangent point)
    (horthogonal : data.metric.inner point normal tangent = 0) :
    (data.affineSecondFundamental scale 0).traceReversedData.secondFundamentalForm point
      (-normal) tangent = -scale * data.secondFundamentalForm point normal tangent := by
  rw [traceReversed_affine_scale_apply]
  simp only [map_neg, neg_apply]
  rw [traceReversedData_apply, horthogonal, mul_zero, sub_zero]
  ring

end

end JSPPenrose.SmoothInitialData
