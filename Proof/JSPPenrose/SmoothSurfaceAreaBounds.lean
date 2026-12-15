module

public import JSPPenrose.SmoothClosedSurface
public import JSPPenrose.RiemannianMapLipschitz

/-!
A differential bound measured in the original metric gives a quadratic area
bound for transported surfaces, including surfaces meeting the boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

namespace SmoothInitialData

theorem map_lipschitz_of_differential_bound (data : SmoothInitialData M) (map : M → M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) {constant : ℝ≥0} (hconstant : 0 < constant)
    (hbound : ∀ point vector, data.tangentNorm (map point)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point vector) ≤
        constant * data.tangentNorm point vector) :
    letI : EMetricSpace M := data.metricEMetricSpace
    LipschitzWith constant map := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let : IsRiemannianManifold (𝓡∂ 3) M := ⟨fun _ _ => rfl⟩
  apply RiemannianVolume.lipschitzWith_of_differential_bound (I := 𝓡∂ 3) (J := 𝓡∂ 3)
    (hsmooth.of_le (by simp)) hconstant
  intro point
  have hnorm : ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) map point‖ ≤ (constant : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ constant.property
    intro vector
    rw [← data.tangentNorm_eq_bundle_norm (map point), ← data.tangentNorm_eq_bundle_norm point]
    exact hbound point vector
  simp only [eNorm, nnNorm]
  exact_mod_cast hnorm

end SmoothInitialData

namespace SmoothClosedSurface

theorem image_realArea_le_of_differential_bound (surface : SmoothClosedSurface M)
    (data : SmoothInitialData M) (map : M → M)
    (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ map) (hembedding : Topology.IsEmbedding map)
    (hderivative : ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point))
    {constant : ℝ≥0} (hconstant : 0 < constant)
    (hbound : ∀ point vector, data.tangentNorm (map point)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map point vector) ≤
        constant * data.tangentNorm point vector) :
    (surface.image map hsmooth hembedding hderivative).realArea data ≤
      (constant : ℝ) ^ 2 * surface.realArea data := by
  let : EMetricSpace M := data.metricEMetricSpace
  exact surface.image_realArea_le data map hsmooth hembedding hderivative
    (data.map_lipschitz_of_differential_bound map hsmooth hconstant hbound).lipschitzOnWith

end SmoothClosedSurface

end

end JSPPenrose
