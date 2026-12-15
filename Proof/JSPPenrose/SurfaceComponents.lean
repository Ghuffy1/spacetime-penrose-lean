module

public import JSPPenrose.ClosedSurface
public import Mathlib.Topology.Connected.LocallyConnected

/-!
Marginal and weakly trapped conditions on the actual connected components
of a compact smooth surface, using its geometric null expansions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ClosedSurface

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem finite_connectedComponents (surface : ClosedSurface M) :
    Finite (ConnectedComponents surface.carrier) := by
  let : LocallyConnectedSpace surface.carrier :=
    ChartedSpace.locallyConnectedSpace SurfacePoint surface.carrier
  infer_instance

def IsComponentwiseMarginal (surface : ClosedSurface M) (data : SmoothInitialData M)
    (normal : surface.embedded.UnitNormalField data) : Prop :=
  ∀ component : ConnectedComponents surface.carrier, ∃ sign : HorizonSign,
    ∀ point : surface.carrier, ConnectedComponents.mk point = component →
      normal.nullExpansion sign point = 0

def IsComponentwiseWeaklyTrapped (surface : ClosedSurface M) (data : SmoothInitialData M)
    (normal : surface.embedded.UnitNormalField data) : Prop :=
  ∀ component : ConnectedComponents surface.carrier, ∃ sign : HorizonSign,
    ∀ point : surface.carrier, ConnectedComponents.mk point = component →
      normal.nullExpansion sign point ≤ 0

theorem isComponentwiseMarginal_iff_exists_signs (surface : ClosedSurface M)
    (data : SmoothInitialData M) (normal : surface.embedded.UnitNormalField data) :
    surface.IsComponentwiseMarginal data normal ↔
      ∃ signs : ConnectedComponents surface.carrier → HorizonSign,
        ∀ point : surface.carrier, normal.nullExpansion (signs (ConnectedComponents.mk point)) point = 0 := by
  classical
  constructor
  · intro h
    choose signs hsigns using h
    exact ⟨signs, fun point => hsigns _ point rfl⟩
  · rintro ⟨signs, hsigns⟩ component
    exact ⟨signs component, fun point hpoint => by simpa only [hpoint] using hsigns point⟩

theorem isComponentwiseWeaklyTrapped_iff_exists_signs (surface : ClosedSurface M)
    (data : SmoothInitialData M) (normal : surface.embedded.UnitNormalField data) :
    surface.IsComponentwiseWeaklyTrapped data normal ↔
      ∃ signs : ConnectedComponents surface.carrier → HorizonSign,
        ∀ point : surface.carrier, normal.nullExpansion (signs (ConnectedComponents.mk point)) point ≤ 0 := by
  classical
  constructor
  · intro h
    choose signs hsigns using h
    exact ⟨signs, fun point => hsigns _ point rfl⟩
  · rintro ⟨signs, hsigns⟩ component
    exact ⟨signs component, fun point hpoint => by simpa only [hpoint] using hsigns point⟩

theorem IsComponentwiseMarginal.weaklyTrapped {surface : ClosedSurface M}
    {data : SmoothInitialData M} {normal : surface.embedded.UnitNormalField data}
    (hmarginal : surface.IsComponentwiseMarginal data normal) :
    surface.IsComponentwiseWeaklyTrapped data normal := by
  intro component
  obtain ⟨sign, hsign⟩ := hmarginal component
  exact ⟨sign, fun point hpoint => (hsign point hpoint).le⟩

theorem isComponentwiseMarginal_timeReverse (surface : ClosedSurface M)
    (data : SmoothInitialData M) (normal : surface.embedded.UnitNormalField data) :
    surface.IsComponentwiseMarginal data.timeReverse normal.timeReverse ↔
      surface.IsComponentwiseMarginal data normal := by
  constructor
  · intro h component
    obtain ⟨sign, hsign⟩ := h component
    refine ⟨sign.opposite, fun point hpoint => ?_⟩
    have hequal := normal.nullExpansion_timeReverse sign.opposite point
    rw [opposite_opposite] at hequal
    exact hequal.symm.trans (hsign point hpoint)
  · intro h component
    obtain ⟨sign, hsign⟩ := h component
    exact ⟨sign.opposite, fun point hpoint =>
      (normal.nullExpansion_timeReverse sign point).trans (hsign point hpoint)⟩

theorem isComponentwiseWeaklyTrapped_timeReverse (surface : ClosedSurface M)
    (data : SmoothInitialData M) (normal : surface.embedded.UnitNormalField data) :
    surface.IsComponentwiseWeaklyTrapped data.timeReverse normal.timeReverse ↔
      surface.IsComponentwiseWeaklyTrapped data normal := by
  constructor
  · intro h component
    obtain ⟨sign, hsign⟩ := h component
    refine ⟨sign.opposite, fun point hpoint => ?_⟩
    have hequal := normal.nullExpansion_timeReverse sign.opposite point
    rw [opposite_opposite] at hequal
    exact hequal.symm.le.trans (hsign point hpoint)
  · intro h component
    obtain ⟨sign, hsign⟩ := h component
    exact ⟨sign.opposite, fun point hpoint =>
      (normal.nullExpansion_timeReverse sign point).le.trans (hsign point hpoint)⟩

end

end JSPPenrose.ClosedSurface
