module

public import JSPPenrose.SmoothEnclosingSurface
public import JSPPenrose.BoundaryPushOpen

/-!
The inward deformation takes every smooth compact enclosing surface to a
smooth compact enclosing surface contained in the manifold interior.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryPushFamily

theorem compose_inward_of_cover (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    (hcover : ∀ point ∈ (𝓡∂ 3).boundary M,
      ∃ center ∈ points, point ∈ (pushes center).activeSet)
    {parameter : ℝ} (hparameter : 0 < parameter) (hsmall : parameter < radius pushes points)
    (point : M) : (𝓡∂ 3).IsInteriorPoint (compose pushes points parameter point) := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint point with hinterior | hboundary
  · exact compose_preserves_interior pushes points hparameter.le hsmall hinterior
  · obtain ⟨center, hcenter, hactive⟩ := hcover point hboundary
    exact compose_active_isInterior pushes points hparameter hsmall hcenter hactive

end BoundaryPushFamily

namespace SmoothInitialData

theorem exists_boundaryPushCover [T2Space M] (data : SmoothInitialData M) :
    ∃ (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M),
      ∀ point ∈ (𝓡∂ 3).boundary M,
        ∃ center ∈ points, point ∈ (pushes center).activeSet := by
  classical
  let pushes : ∀ point : M, BoundaryLocalPush point := fun point =>
    Classical.choice (exists_boundaryLocalPush point)
  obtain ⟨cover, hcover⟩ := data.compact_boundary.elim_finite_subcover
    (fun point => (pushes point).activeSet) (fun point => (pushes point).activeSet_isOpen) (by
      intro point _
      exact mem_iUnion.mpr ⟨point, (pushes point).center_mem_activeSet⟩)
  refine ⟨pushes, cover.toList, ?_⟩
  intro point hboundary
  have hmember := hcover hboundary
  obtain ⟨center, hmember⟩ := mem_iUnion.mp hmember
  obtain ⟨hcenter, hactive⟩ := mem_iUnion.mp hmember
  exact ⟨center, by simpa only [Finset.mem_toList] using hcenter, hactive⟩

end SmoothInitialData

namespace SmoothClosedSurface

variable [T2Space M]

def push (surface : SmoothClosedSurface M) (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 ≤ parameter)
    (hsmall : parameter < BoundaryPushFamily.radius pushes points) : SmoothClosedSurface M :=
  surface.image (BoundaryPushFamily.compose pushes points parameter)
    (BoundaryPushFamily.compose_contMDiff pushes points hparameter hsmall)
    (BoundaryPushFamily.compose_isClosedEmbedding pushes points hparameter hsmall).isEmbedding
    (BoundaryPushFamily.compose_mfderiv_injective pushes points hparameter hsmall)

theorem push_carrier (surface : SmoothClosedSurface M) (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 ≤ parameter)
    (hsmall : parameter < BoundaryPushFamily.radius pushes points) :
    (surface.push pushes points hparameter hsmall).carrier =
      BoundaryPushFamily.compose pushes points parameter '' surface.carrier := rfl

theorem push_encloses (surface : SmoothClosedSurface M)
    (hencloses : surface.Encloses ((𝓡∂ 3).boundary M))
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    (hcover : ∀ point ∈ (𝓡∂ 3).boundary M,
      ∃ center ∈ points, point ∈ (pushes center).activeSet)
    {parameter : ℝ} (hparameter : 0 < parameter)
    (hsmall : parameter < BoundaryPushFamily.radius pushes points) :
    (surface.push pushes points hparameter.le hsmall).Encloses ((𝓡∂ 3).boundary M) := by
  apply surface.image_encloses hencloses
    (BoundaryPushFamily.compose pushes points parameter)
    (BoundaryPushFamily.compose_contMDiff pushes points hparameter.le hsmall)
    (BoundaryPushFamily.compose_isClosedEmbedding pushes points hparameter.le hsmall)
    (BoundaryPushFamily.compose_mfderiv_injective pushes points hparameter.le hsmall)
    (BoundaryPushFamily.compose_inward_of_cover pushes points hcover hparameter hsmall)
    (fun region hopen hinterior =>
      BoundaryPushFamily.compose_image_isOpen pushes points hparameter.le hsmall hopen hinterior)
    (BoundaryPushFamily.motionSet_compact pushes points)
  intro point hpoint
  exact BoundaryPushFamily.compose_eq_self_off pushes points parameter hpoint

theorem push_disjoint_boundary (surface : SmoothClosedSurface M)
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    (hcover : ∀ point ∈ (𝓡∂ 3).boundary M,
      ∃ center ∈ points, point ∈ (pushes center).activeSet)
    {parameter : ℝ} (hparameter : 0 < parameter)
    (hsmall : parameter < BoundaryPushFamily.radius pushes points) :
    Disjoint ((𝓡∂ 3).boundary M) (surface.push pushes points hparameter.le hsmall).carrier :=
  surface.image_disjoint_boundary (BoundaryPushFamily.compose pushes points parameter)
    (BoundaryPushFamily.compose_contMDiff pushes points hparameter.le hsmall)
    (BoundaryPushFamily.compose_isClosedEmbedding pushes points hparameter.le hsmall).isEmbedding
    (BoundaryPushFamily.compose_mfderiv_injective pushes points hparameter.le hsmall)
    (BoundaryPushFamily.compose_inward_of_cover pushes points hcover hparameter hsmall)

end SmoothClosedSurface

namespace SmoothInitialData

theorem interiorSmoothEnclosingSurfaces_nonempty [T2Space M] (data : SmoothInitialData M) :
    data.interiorSmoothEnclosingSurfaces.Nonempty := by
  obtain ⟨pushes, points, hcover⟩ := data.exists_boundaryPushCover
  let parameter := BoundaryPushFamily.radius pushes points / 2
  have hpositive : 0 < parameter := by
    dsimp [parameter]
    exact half_pos (BoundaryPushFamily.radius_pos pushes points)
  have hsmall : parameter < BoundaryPushFamily.radius pushes points := by
    dsimp [parameter]
    exact half_lt_self (BoundaryPushFamily.radius_pos pushes points)
  let boundary := data.boundarySurface.toSmoothClosedSurface
  refine ⟨boundary.push pushes points hpositive.le hsmall, ?_, ?_⟩
  · exact boundary.push_encloses
      (data.boundarySurface.toSmoothClosedSurface_encloses data.boundarySurface_encloses)
      pushes points hcover hpositive hsmall
  · exact boundary.push_disjoint_boundary pushes points hcover hpositive hsmall

end SmoothInitialData

end

end JSPPenrose
