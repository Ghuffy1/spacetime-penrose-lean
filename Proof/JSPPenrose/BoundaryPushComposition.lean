module

public import JSPPenrose.BoundaryLocalPush

/-!
A finite family of local inward pushes gives a smooth global closed embedding
into the manifold interior. The construction fixes the complement of one
compact set and starts at the identity.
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

def compose (pushes : ∀ point : M, BoundaryLocalPush point) : List M → ℝ → M → M
  | [], _ => id
  | point :: rest, parameter => (pushes point).map parameter ∘ compose pushes rest parameter

def radius (pushes : ∀ point : M, BoundaryLocalPush point) : List M → ℝ
  | [] => 1
  | point :: rest => min (pushes point).radius (radius pushes rest)

def motionSet (pushes : ∀ point : M, BoundaryLocalPush point) : List M → Set M
  | [] => ∅
  | point :: rest => (pushes point).motionSet ∪ motionSet pushes rest

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem radius_pos (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M) :
    0 < radius pushes points := by
  induction points with
  | nil => exact zero_lt_one
  | cons point rest ih => exact lt_min (pushes point).radius_pos ih

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem motionSet_compact (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M) :
    IsCompact (motionSet pushes points) := by
  induction points with
  | nil => exact isCompact_empty
  | cons point rest ih => exact (pushes point).motionSet_compact.union ih

theorem compose_zero (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M) :
    compose pushes points 0 = id := by
  funext point
  induction points with
  | nil => rfl
  | cons center rest ih =>
      change (pushes center).map 0 (compose pushes rest 0 point) = point
      rw [(pushes center).map_zero, ih]
      rfl

theorem compose_eq_self_off (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    (parameter : ℝ) {point : M} (hpoint : point ∉ motionSet pushes points) :
    compose pushes points parameter point = point := by
  induction points with
  | nil => rfl
  | cons center rest ih =>
      have hfirst : point ∉ (pushes center).motionSet := fun h => hpoint (Or.inl h)
      have hrest : point ∉ motionSet pushes rest := fun h => hpoint (Or.inr h)
      change (pushes center).map parameter (compose pushes rest parameter point) = point
      rw [ih hrest, (pushes center).map_eq_self_off parameter hfirst]

theorem compose_preserves_interior (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 ≤ parameter)
    (hsmall : parameter < radius pushes points) {point : M}
    (hpoint : (𝓡∂ 3).IsInteriorPoint point) :
    (𝓡∂ 3).IsInteriorPoint (compose pushes points parameter point) := by
  induction points with
  | nil => exact hpoint
  | cons center rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes center).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes center).radius (radius pushes rest))
      exact (pushes center).map_preserves_interior hparameter hfirst (ih hrest)

theorem compose_isInterior_or_eq (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 < parameter)
    (hsmall : parameter < radius pushes points) (point : M) :
    (𝓡∂ 3).IsInteriorPoint (compose pushes points parameter point) ∨
      compose pushes points parameter point = point := by
  induction points with
  | nil => exact Or.inr rfl
  | cons center rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes center).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes center).radius (radius pushes rest))
      rcases ih hrest with hinterior | hfixed
      · exact Or.inl ((pushes center).map_preserves_interior hparameter.le hfirst hinterior)
      · change (𝓡∂ 3).IsInteriorPoint ((pushes center).map parameter
          (compose pushes rest parameter point)) ∨
          (pushes center).map parameter (compose pushes rest parameter point) = point
        rw [hfixed]
        exact (pushes center).map_isInterior_or_eq hparameter hfirst point

theorem compose_active_isInterior (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 < parameter)
    (hsmall : parameter < radius pushes points) {point center : M}
    (hcenter : center ∈ points) (hactive : point ∈ (pushes center).activeSet) :
    (𝓡∂ 3).IsInteriorPoint (compose pushes points parameter point) := by
  induction points with
  | nil => simp at hcenter
  | cons first rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes first).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes first).radius (radius pushes rest))
      rcases List.mem_cons.mp hcenter with hequal | hmember
      · subst center
        rcases compose_isInterior_or_eq pushes rest hparameter hrest point with hinterior | hfixed
        · exact (pushes first).map_preserves_interior hparameter.le hfirst hinterior
        · change (𝓡∂ 3).IsInteriorPoint ((pushes first).map parameter
            (compose pushes rest parameter point))
          rw [hfixed]
          exact (pushes first).map_activeSet_isInterior hparameter hfirst hactive
      · exact (pushes first).map_preserves_interior hparameter.le hfirst (ih hrest hmember)

theorem compose_contMDiff [T2Space M] (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 ≤ parameter)
    (hsmall : parameter < radius pushes points) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (compose pushes points parameter) := by
  induction points with
  | nil => exact contMDiff_id
  | cons center rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes center).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes center).radius (radius pushes rest))
      exact ((pushes center).map_contMDiff hparameter hfirst).comp (ih hrest)

theorem compose_isClosedEmbedding [T2Space M] (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 ≤ parameter)
    (hsmall : parameter < radius pushes points) :
    IsClosedEmbedding (compose pushes points parameter) := by
  induction points with
  | nil => exact IsClosedEmbedding.id
  | cons center rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes center).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes center).radius (radius pushes rest))
      exact ((pushes center).map_isClosedEmbedding hparameter hfirst).comp (ih hrest)

end BoundaryPushFamily

namespace SmoothInitialData

theorem exists_global_inward_embedding [T2Space M] (data : SmoothInitialData M) :
    ∃ (radius : ℝ) (motionSet : Set M) (deformation : ℝ → M → M),
      0 < radius ∧ IsCompact motionSet ∧ deformation 0 = id ∧
      (∀ parameter, 0 ≤ parameter → parameter < radius →
        ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (deformation parameter) ∧
          IsClosedEmbedding (deformation parameter)) ∧
      (∀ parameter, 0 < parameter → parameter < radius →
        ∀ point, (𝓡∂ 3).IsInteriorPoint (deformation parameter point)) ∧
      (∀ parameter point, point ∉ motionSet → deformation parameter point = point) := by
  classical
  let pushes : ∀ point : M, BoundaryLocalPush point := fun point =>
    Classical.choice (exists_boundaryLocalPush point)
  obtain ⟨cover, hcover⟩ := data.compact_boundary.elim_finite_subcover
    (fun point => (pushes point).activeSet) (fun point => (pushes point).activeSet_isOpen) (by
      intro point _
      exact mem_iUnion.mpr ⟨point, (pushes point).center_mem_activeSet⟩)
  let points := cover.toList
  refine ⟨BoundaryPushFamily.radius pushes points, BoundaryPushFamily.motionSet pushes points,
    BoundaryPushFamily.compose pushes points, BoundaryPushFamily.radius_pos pushes points,
    BoundaryPushFamily.motionSet_compact pushes points, BoundaryPushFamily.compose_zero pushes points,
    ?_, ?_, ?_⟩
  · intro parameter hparameter hsmall
    exact ⟨BoundaryPushFamily.compose_contMDiff pushes points hparameter hsmall,
      BoundaryPushFamily.compose_isClosedEmbedding pushes points hparameter hsmall⟩
  · intro parameter hparameter hsmall point
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint point with hinterior | hboundary
    · exact BoundaryPushFamily.compose_preserves_interior pushes points hparameter.le hsmall hinterior
    · have hmember := hcover hboundary
      obtain ⟨center, hmember⟩ := mem_iUnion.mp hmember
      obtain ⟨hcenter, hactive⟩ := mem_iUnion.mp hmember
      exact BoundaryPushFamily.compose_active_isInterior pushes points hparameter hsmall
        (by simpa only [points, Finset.mem_toList] using hcenter) hactive
  · intro parameter point hpoint
    exact BoundaryPushFamily.compose_eq_self_off pushes points parameter hpoint

end SmoothInitialData

end

end JSPPenrose
