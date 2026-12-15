module

public import JSPPenrose.SmoothSurfaceLocalChart

/-!
Smooth half-space coordinates for a hypersurface patch lying in the ambient
interior. A tangential coordinate supplies the positive half-space coordinate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorImmersionModel

noncomputable section

open Manifold Set Topology WithLp
open scoped ContDiff Manifold Topology

def splitLinear : (SurfacePoint × ℝ) ≃ₗ[ℝ] SpatialPoint where
  toFun point := toLp 2 ![point.1 0, point.1 1, point.2]
  invFun point := (toLp 2 ![point 0, point 1], point 2)
  left_inv point := by
    apply Prod.ext
    · ext index
      fin_cases index <;> rfl
    · rfl
  right_inv point := by
    ext index
    fin_cases index <;> rfl
  map_add' first second := by
    ext index
    fin_cases index <;> rfl
  map_smul' scalar point := by
    ext index
    fin_cases index <;> rfl

def split : (SurfacePoint × ℝ) ≃L[ℝ] SpatialPoint :=
  splitLinear.toContinuousLinearEquiv

def shiftVector (shift : ℝ) : SurfacePoint := toLp 2 ![shift, 0]

def affineCoordinates (shift : ℝ) : (SurfacePoint × ℝ) ≃ₜ SpatialPoint :=
  (Homeomorph.addRight (shiftVector shift, (0 : ℝ))).trans split.toHomeomorph

def modelInterior : OpenPartialHomeomorph SpatialPoint (EuclideanHalfSpace 3) where
  toFun := (𝓡∂ 3).symm
  invFun := 𝓡∂ 3
  source := {point | 0 < point 0}
  target := {point | 0 < point.val 0}
  map_source' point hpoint := by
    change 0 < ((𝓡∂ 3) ((𝓡∂ 3).symm point)) 0
    rw [(𝓡∂ 3).right_inv (show point ∈ range (𝓡∂ 3) from ⟨⟨point, hpoint.le⟩, rfl⟩)]
    exact hpoint
  map_target' _ hpoint := hpoint
  left_inv' point hpoint :=
    (𝓡∂ 3).right_inv (show point ∈ range (𝓡∂ 3) from ⟨⟨point, hpoint.le⟩, rfl⟩)
  right_inv' point _ := (𝓡∂ 3).left_inv point
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := (𝓡∂ 3).continuousOn_symm
  continuousOn_invFun := (𝓡∂ 3).continuous.continuousOn

def chart (shift : ℝ) : OpenPartialHomeomorph (SurfacePoint × ℝ) (EuclideanHalfSpace 3) :=
  (affineCoordinates shift).toOpenPartialHomeomorph.trans modelInterior

theorem affineCoordinates_first (shift : ℝ) (point : SurfacePoint × ℝ) :
    affineCoordinates shift point 0 = point.1 0 + shift := rfl

theorem chart_mem_source (shift : ℝ) {point : SurfacePoint × ℝ}
    (hpoint : 0 < point.1 0 + shift) : point ∈ (chart shift).source :=
  ⟨mem_univ _, hpoint⟩

theorem chart_extend (shift : ℝ) {point : SurfacePoint × ℝ} (hpoint : point ∈ (chart shift).source) :
    (chart shift).extend (𝓡∂ 3) point = split (point + (shiftVector shift, 0)) := by
  change (𝓡∂ 3) ((𝓡∂ 3).symm (affineCoordinates shift point)) = affineCoordinates shift point
  exact (𝓡∂ 3).right_inv
    (show affineCoordinates shift point ∈ range (𝓡∂ 3) from
      ⟨⟨affineCoordinates shift point, hpoint.2.le⟩, rfl⟩)

theorem chart_smooth (shift : ℝ) :
    ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ (chart shift) (chart shift).source := by
  have haffine : ContDiff ℝ ∞ (affineCoordinates shift) := by
    change ContDiff ℝ ∞ (fun point : SurfacePoint × ℝ => split (point + (shiftVector shift, 0)))
    fun_prop
  apply (𝓡∂ 3).contMDiffOn_symm.comp haffine.contMDiff.contMDiffOn
  intro point hpoint
  exact ⟨⟨affineCoordinates shift point, hpoint.2.le⟩, rfl⟩

theorem chart_symm_smooth (shift : ℝ) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ (chart shift).symm (chart shift).target := by
  have haffine : ContDiff ℝ ∞ (affineCoordinates shift).symm := by
    change ContDiff ℝ ∞ (fun point : SpatialPoint => split.symm point - (shiftVector shift, 0))
    fun_prop
  exact haffine.contMDiff.comp_contMDiffOn (𝓡∂ 3).contMDiff.contMDiffOn

end

end JSPPenrose.InteriorImmersionModel
