module

public import JSPPenrose.LevelTensorTrace
public import JSPPenrose.LevelSetMeanCurvature

/-!
Each regular slice of a smooth defining-function family carries the
actual unit gradient normal. Its signed expansion equals the intrinsic
level expansion of the same global defining function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

namespace EmbeddedSurface

def levelUnitNormal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (constant : ℝ) (hlevel : ∀ point, function (surface.map point) = constant) :
    surface.UnitNormalField data where
  value point := data.unitGradient function (surface.map point)
  isUnitNormal point := data.unitGradient_isUnitNormalAt surface point (hfunction (surface.map point))
    (hregular point) (Eventually.of_forall fun other => (hlevel other).trans (hlevel point).symm)
  exists_extension point := ⟨data.unitGradient function,
    data.unitGradient_smooth (hfunction (surface.map point)) (hregular point),
    Eventually.of_forall fun _ => rfl⟩

theorem levelUnitNormal_expansion (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (constant : ℝ) (hlevel : ∀ point, function (surface.map point) = constant)
    (sign : HorizonSign) (point : S) :
    (surface.levelUnitNormal data function hfunction hregular constant hlevel).nullExpansion sign point =
      data.levelMeanCurvature function (surface.map point) +
        sign.factor * data.levelTensorTrace function (surface.map point) := by
  let normal := surface.levelUnitNormal data function hfunction hregular constant hlevel
  rw [normal.nullExpansion_eq_of_extension sign point (data.unitGradient function)
    ((data.unitGradient_smooth (hfunction (surface.map point)) (hregular point)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun _ => rfl), surface.nullExpansion_eq]
  change surface.meanCurvature data (data.unitGradient function) point + _ = _
  simpa only [surface.meanCurvature_unitGradient data point (hfunction (surface.map point))
    (hregular point), SmoothInitialData.levelMeanCurvature, SmoothInitialData.levelTensorTrace]

end EmbeddedSurface

end

end JSPPenrose
