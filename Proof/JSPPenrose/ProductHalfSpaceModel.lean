module

public import JSPPenrose.BoundaryModel
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
The product of a two-dimensional coordinate space with the one-dimensional
half-space model is the actual three-dimensional half-space, with time first.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Manifold Set WithLp
open scoped ContDiff Manifold Topology

def halfSpaceAmbientEquiv : (SurfacePoint × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] SpatialPoint :=
  ((ContinuousLinearEquiv.refl ℝ SurfacePoint).prodCongr
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))).trans BoundaryModel.split

theorem halfSpaceAmbientEquiv_zero (point : SurfacePoint × EuclideanSpace ℝ (Fin 1)) :
    halfSpaceAmbientEquiv point 0 = point.2 0 := rfl

theorem halfSpaceAmbientEquiv_succ (point : SurfacePoint × EuclideanSpace ℝ (Fin 1)) (index : Fin 2) :
    halfSpaceAmbientEquiv point index.succ = point.1 index := rfl

def halfSpaceHomeomorph : (SurfacePoint × EuclideanHalfSpace 1) ≃ₜ EuclideanHalfSpace 3 where
  toFun point := ⟨halfSpaceAmbientEquiv (point.1, point.2.val), point.2.property⟩
  invFun point := (BoundaryModel.projection point.val,
    ⟨WithLp.toLp 2 (fun _ : Fin 1 => point.val 0), point.property⟩)
  left_inv point := by
    apply Prod.ext
    · ext index
      rfl
    · apply Subtype.ext
      ext index
      have hindex : index = 0 := Subsingleton.elim _ _
      subst index
      rfl
  right_inv point := by
    apply Subtype.ext
    ext index
    exact Fin.cases rfl (fun _ => rfl) index
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact halfSpaceAmbientEquiv.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    apply Continuous.prodMk
    · exact BoundaryModel.projection.continuous.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
        (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

def intervalProductModel :
    ModelWithCorners ℝ (SurfacePoint × EuclideanSpace ℝ (Fin 1))
      (SurfacePoint × EuclideanHalfSpace 1) :=
  (𝓡 2).prod (𝓡∂ 1)

def halfSpaceProductModel : ModelWithCorners ℝ SpatialPoint (SurfacePoint × EuclideanHalfSpace 1) :=
  intervalProductModel.transContinuousLinearEquiv halfSpaceAmbientEquiv

theorem halfSpaceProductModel_apply (point : SurfacePoint × EuclideanHalfSpace 1) :
    halfSpaceProductModel point = (halfSpaceHomeomorph point).val := rfl

theorem halfSpaceProductModel_coe :
    (halfSpaceProductModel : (SurfacePoint × EuclideanHalfSpace 1) → SpatialPoint) =
      (𝓡∂ 3) ∘ halfSpaceHomeomorph := rfl

theorem halfSpaceHomeomorph_normal (point : SurfacePoint × EuclideanHalfSpace 1) :
    (halfSpaceHomeomorph point).val 0 = point.2.val 0 := rfl

theorem halfSpaceHomeomorph_boundary_iff (point : SurfacePoint × EuclideanHalfSpace 1) :
    (halfSpaceHomeomorph point).val 0 = 0 ↔ point.2.val 0 = 0 := Iff.rfl

theorem halfSpaceHomeomorph_interior_iff (point : SurfacePoint × EuclideanHalfSpace 1) :
    0 < (halfSpaceHomeomorph point).val 0 ↔ 0 < point.2.val 0 := Iff.rfl

end

end JSPPenrose.ProductCollar
