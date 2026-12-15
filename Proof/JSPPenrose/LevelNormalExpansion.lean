module

public import JSPPenrose.CollarSliceNormal

/-!
The level scalar computes the signed expansion of any actual surface
normal that agrees locally with its unit gradient. The identity applies
pointwise and does not require a global marginality assumption.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem nullExpansion_eq_levelExpansion (normal : surface.UnitNormalField data)
    (function : M → ℝ) (point : S)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other)
    (sign : HorizonSign) :
    normal.nullExpansion sign point =
      data.levelMeanCurvature function (surface.map point) +
        sign.factor * data.levelTensorTrace function (surface.map point) := by
  rw [normal.nullExpansion_eq_of_extension sign point (data.unitGradient function)
    ((data.unitGradient_smooth hfunction hregular).mdifferentiableAt (by simp)) hagrees,
    surface.nullExpansion_eq]
  change surface.meanCurvature data (data.unitGradient function) point + _ = _
  simpa only [surface.meanCurvature_unitGradient data point hfunction hregular,
    SmoothInitialData.levelMeanCurvature, SmoothInitialData.levelTensorTrace]

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
