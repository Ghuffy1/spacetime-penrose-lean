module

public import JSPPenrose.SmoothMetricPullback
public import JSPPenrose.GlobalInitialData

/-!
Pullback of both fields of smooth initial data along a smooth immersion
between three-manifolds with the campaign's half-space model.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

def pullback (data : SmoothInitialData M) (map : N → M)
    (hmap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hboundary : IsCompact ((𝓡∂ 3).boundary N)) : SmoothInitialData N where
  metric := SmoothMetricPullback.metric data.metric map hmap hinjective
  secondFundamentalForm := SmoothMetricPullback.tensor data.secondFundamentalForm map
  tensor_symmetric point first second := data.tensor_symmetric (map point)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second)
  tensor_smooth := SmoothMetricPullback.tensor_smooth data.secondFundamentalForm data.tensor_smooth map hmap
  compact_boundary := hboundary

theorem pullback_metric_apply (data : SmoothInitialData M) (map : N → M)
    (hmap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hboundary : IsCompact ((𝓡∂ 3).boundary N))
    (point : N) (first second : SpatialTangent point) :
    (data.pullback map hmap hinjective hboundary).metric.inner point first second =
      data.metric.inner (map point) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second) := rfl

theorem pullback_tensor_apply (data : SmoothInitialData M) (map : N → M)
    (hmap : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    (hboundary : IsCompact ((𝓡∂ 3).boundary N))
    (point : N) (first second : SpatialTangent point) :
    (data.pullback map hmap hinjective hboundary).secondFundamentalForm point first second =
      data.secondFundamentalForm (map point) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point first)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point second) := rfl

end

end JSPPenrose.SmoothInitialData
