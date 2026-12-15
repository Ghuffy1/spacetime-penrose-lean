module

public import JSPPenrose.ClosedSurface

/-!
The boundary plane of the three-dimensional half-space model, with its
two-dimensional coordinates and linear inclusion into the ambient model.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryModel

noncomputable section

open Manifold Set WithLp
open scoped Topology ContDiff Manifold

def splitLinearEquiv : (SurfacePoint × ℝ) ≃ₗ[ℝ] SpatialPoint where
  toFun point := toLp 2 (Fin.cons point.2 (fun i => point.1 i))
  invFun point := (toLp 2 (Fin.tail point), point 0)
  left_inv point := by
    apply Prod.ext
    · ext i
      rfl
    · rfl
  right_inv point := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_add' first second := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i
  map_smul' scalar point := by
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

def split : (SurfacePoint × ℝ) ≃L[ℝ] SpatialPoint :=
  splitLinearEquiv.toContinuousLinearEquiv

def inclusion : SurfacePoint →L[ℝ] SpatialPoint :=
  split.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ SurfacePoint ℝ)

def projection : SpatialPoint →L[ℝ] SurfacePoint :=
  (ContinuousLinearMap.fst ℝ SurfacePoint ℝ).comp split.symm.toContinuousLinearMap

theorem inclusion_zero (point : SurfacePoint) : inclusion point 0 = 0 := rfl

theorem inclusion_succ (point : SurfacePoint) (index : Fin 2) :
    inclusion point index.succ = point index := rfl

theorem projection_apply (point : SpatialPoint) (index : Fin 2) :
    projection point index = point index.succ := rfl

theorem projection_inclusion (point : SurfacePoint) : projection (inclusion point) = point := by
  ext index
  rfl

theorem inclusion_projection {point : SpatialPoint} (hpoint : point 0 = 0) :
    inclusion (projection point) = point := by
  ext index
  refine Fin.cases ?_ (fun _ => rfl) index
  exact hpoint.symm

def halfSpaceInclusion (point : SurfacePoint) : EuclideanHalfSpace 3 :=
  ⟨inclusion point, by rw [inclusion_zero]⟩

abbrev ModelBoundary := {point : EuclideanHalfSpace 3 // point.val 0 = 0}

def boundaryHomeomorph : SurfacePoint ≃ₜ ModelBoundary where
  toFun point := ⟨halfSpaceInclusion point, inclusion_zero point⟩
  invFun point := projection point.val.val
  left_inv := projection_inclusion
  right_inv point := by
    apply Subtype.ext
    apply Subtype.ext
    exact inclusion_projection point.property
  continuous_toFun := (inclusion.continuous.subtype_mk _).subtype_mk _
  continuous_invFun := projection.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem boundaryHomeomorph_apply (point : SurfacePoint) :
    (boundaryHomeomorph point).val = halfSpaceInclusion point := rfl

theorem boundaryHomeomorph_symm_apply (point : ModelBoundary) :
    boundaryHomeomorph.symm point = projection point.val.val := rfl

theorem halfSpaceInclusion_continuous : Continuous halfSpaceInclusion :=
  inclusion.continuous.subtype_mk _

theorem halfSpaceInclusion_isImmersion :
    IsImmersion (𝓡 2) (𝓡∂ 3) ∞ halfSpaceInclusion := by
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro point
  apply IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    halfSpaceInclusion_continuous.continuousAt split
  intro other hother
  simp only [Function.comp_apply]
  rfl

theorem halfSpaceInclusion_isEmbedding : Topology.IsEmbedding halfSpaceInclusion :=
  Topology.IsEmbedding.subtypeVal.comp boundaryHomeomorph.isEmbedding

theorem halfSpaceInclusion_isSmoothEmbedding :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ halfSpaceInclusion :=
  ⟨halfSpaceInclusion_isImmersion, halfSpaceInclusion_isEmbedding⟩

theorem halfSpaceInclusion_smooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ halfSpaceInclusion :=
  halfSpaceInclusion_isSmoothEmbedding.contMDiff

end

end JSPPenrose.BoundaryModel
