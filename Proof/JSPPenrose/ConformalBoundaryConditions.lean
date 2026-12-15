module

public import JSPPenrose.ConformalSurfaceExpansion
public import JSPPenrose.OriginalBoundaryConditions

/-!
The conformally rescaled normal is the canonical inward normal of the
original boundary. Componentwise marginal and weakly trapped conditions
are expressed by the corresponding Robin conditions with the same signs.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace ClosedSurface

theorem conformal_isComponentwiseMarginal_iff (surface : ClosedSurface M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (normal : surface.embedded.UnitNormalField data) :
    surface.IsComponentwiseMarginal (data.conformal factor hsmooth hpositive)
        (normal.conformal factor hsmooth hpositive) ↔
      ∃ signs : ConnectedComponents surface.carrier → HorizonSign,
        ∀ point : surface.carrier,
          factor point.val * normal.nullExpansion (signs (ConnectedComponents.mk point)) point +
            4 * mvfderiv (I := 𝓡∂ 3) factor point.val (normal.value point) = 0 := by
  rw [surface.isComponentwiseMarginal_iff_exists_signs]
  apply exists_congr
  intro signs
  apply forall_congr'
  intro point
  exact normal.conformal_marginal_iff factor hsmooth hpositive (signs (ConnectedComponents.mk point)) point

theorem conformal_isComponentwiseWeaklyTrapped_iff
    (surface : ClosedSurface M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (normal : surface.embedded.UnitNormalField data) :
    surface.IsComponentwiseWeaklyTrapped (data.conformal factor hsmooth hpositive)
        (normal.conformal factor hsmooth hpositive) ↔
      ∃ signs : ConnectedComponents surface.carrier → HorizonSign,
        ∀ point : surface.carrier,
          factor point.val * normal.nullExpansion (signs (ConnectedComponents.mk point)) point +
            4 * mvfderiv (I := 𝓡∂ 3) factor point.val (normal.value point) ≤ 0 := by
  rw [surface.isComponentwiseWeaklyTrapped_iff_exists_signs]
  apply exists_congr
  intro signs
  apply forall_congr'
  intro point
  exact normal.conformal_weaklyTrapped_iff factor hsmooth hpositive (signs (ConnectedComponents.mk point)) point

end ClosedSurface

namespace SmoothInitialData

theorem conformal_boundaryUnitNormal (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) :
    (data.conformal factor hsmooth hpositive).boundaryUnitNormal =
      data.boundaryUnitNormal.conformal factor hsmooth hpositive := by
  apply EmbeddedSurface.UnitNormalField.ext_value
  intro point
  change (data.conformal factor hsmooth hpositive).unitGradient (BoundaryPoint.height point) point.val =
    (factor point.val ^ 2)⁻¹ • data.unitGradient (BoundaryPoint.height point) point.val
  exact data.conformal_unitGradient factor hsmooth hpositive (BoundaryPoint.height point) point.val

theorem conformal_boundaryNullExpansion_weighted (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (sign : HorizonSign) (point : BoundaryPoint M) :
    factor point.val ^ 3 * (data.conformal factor hsmooth hpositive).boundaryUnitNormal.nullExpansion
        sign point =
      factor point.val * data.boundaryUnitNormal.nullExpansion sign point +
        4 * mvfderiv (I := 𝓡∂ 3) factor point.val (data.boundaryUnitNormal.value point) := by
  rw [data.conformal_boundaryUnitNormal]
  exact data.boundaryUnitNormal.conformal_nullExpansion_weighted factor hsmooth hpositive sign point

theorem conformal_hasMarginalBoundary_iff (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) :
    (data.conformal factor hsmooth hpositive).HasMarginalBoundary ↔
      ∃ signs : ConnectedComponents (BoundaryPoint M) → HorizonSign,
        ∀ point : BoundaryPoint M,
          factor point.val * data.boundaryUnitNormal.nullExpansion
              (signs (ConnectedComponents.mk point)) point +
            4 * mvfderiv (I := 𝓡∂ 3) factor point.val (data.boundaryUnitNormal.value point) = 0 := by
  change data.boundarySurface.IsComponentwiseMarginal (data.conformal factor hsmooth hpositive)
    (data.conformal factor hsmooth hpositive).boundaryUnitNormal ↔ _
  rw [data.conformal_boundaryUnitNormal]
  exact data.boundarySurface.conformal_isComponentwiseMarginal_iff data factor hsmooth hpositive
    data.boundaryUnitNormal

end SmoothInitialData

end

end JSPPenrose
