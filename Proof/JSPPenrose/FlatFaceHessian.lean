module

public import JSPPenrose.BoundaryModel
public import JSPPenrose.EllipticCoordinateOperator

/-!
At a local maximum on a flat coordinate face, the first derivative is
normal and the second derivative is nonpositive in every face direction.
The restriction is differentiated through its actual linear inclusion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology ContDiff

theorem secondFDeriv_comp_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (linear : E →L[ℝ] F) (function : F → ℝ) (point first second : E)
    (hsmooth : ContDiffAt ℝ 2 function (linear point)) :
    fderiv ℝ (fderiv ℝ (function ∘ linear)) point first second =
      fderiv ℝ (fderiv ℝ function) (linear point) (linear first) (linear second) := by
  let restricted := function ∘ linear
  have hrestricted : ContDiffAt ℝ 2 restricted point :=
    hsmooth.comp point linear.contDiff.contDiffAt
  have hnear : ∀ᶠ other in 𝓝 point,
      DifferentiableAt ℝ function (linear other) :=
    linear.continuous.continuousAt.eventually
      ((hsmooth.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
  have hscalar : (fun other => fderiv ℝ restricted other second) =ᶠ[𝓝 point]
      (fun other => fderiv ℝ function (linear other) (linear second)) := by
    filter_upwards [hnear] with other hother
    simp only [restricted, fderiv_comp other hother linear.differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have hleft := ((hrestricted.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const second point)
  have hright := (((hsmooth.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp point linear.hasFDerivAt).clm_apply
      (hasFDerivAt_const (linear second) point)
  have hequal := congrArg (fun derivative : E →L[ℝ] ℝ => derivative first)
    (hscalar.fderiv_eq (𝕜 := ℝ))
  simp only [Function.comp_apply] at hright
  rw [hleft.fderiv, hright.fderiv] at hequal
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.map_zero, zero_add,
    ContinuousLinearMap.flip_apply] using hequal

theorem firstDerivative_flat_face (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point 0 = 0)
    (hsmooth : ContDiffAt ℝ 2 function point)
    (hmaximum : IsLocalMax (function ∘ BoundaryModel.inclusion)
      (BoundaryModel.projection point)) (vector : SpatialPoint) (hvector : vector 0 = 0) :
    fderiv ℝ function point vector = 0 := by
  have hbase := BoundaryModel.inclusion_projection hpoint
  have hvector' := BoundaryModel.inclusion_projection hvector
  have hchain := fderiv_comp (BoundaryModel.projection point)
    (hbase.symm ▸ hsmooth.differentiableAt (by decide))
    BoundaryModel.inclusion.differentiableAt
  have hzero := congrArg
    (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative (BoundaryModel.projection vector))
    hmaximum.fderiv_eq_zero
  rw [hchain, ContinuousLinearMap.fderiv] at hzero
  simpa only [ContinuousLinearMap.comp_apply, hbase, hvector',
    ContinuousLinearMap.zero_apply] using hzero

theorem secondDerivative_flat_face (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point 0 = 0)
    (hsmooth : ContDiffAt ℝ 2 function point)
    (hmaximum : IsLocalMax (function ∘ BoundaryModel.inclusion)
      (BoundaryModel.projection point)) (vector : SpatialPoint) (hvector : vector 0 = 0) :
    fderiv ℝ (fderiv ℝ function) point vector vector ≤ 0 := by
  have hbase := BoundaryModel.inclusion_projection hpoint
  have hvector' := BoundaryModel.inclusion_projection hvector
  have hrestricted : ContDiffAt ℝ 2 (function ∘ BoundaryModel.inclusion)
      (BoundaryModel.projection point) :=
    (hbase.symm ▸ hsmooth).comp _ BoundaryModel.inclusion.contDiff.contDiffAt
  have hnonpositive := hmaximum.fderiv_fderiv_nonpos hrestricted
    (BoundaryModel.projection vector)
  rw [secondFDeriv_comp_linear BoundaryModel.inclusion function _ _ _
    (hbase.symm ▸ hsmooth), hbase, hvector'] at hnonpositive
  exact hnonpositive

theorem derivative_eq_normal_at_flat_face_maximum
    (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point 0 = 0) (hsmooth : ContDiffAt ℝ 2 function point)
    (hmaximum : IsLocalMax (function ∘ BoundaryModel.inclusion)
      (BoundaryModel.projection point)) (vector : SpatialPoint) :
    fderiv ℝ function point vector =
      fderiv ℝ function point (spatialDirection 0) * vector 0 := by
  let tangential := vector - vector 0 • spatialDirection 0
  have htangential : tangential 0 = 0 := by
    simp [tangential, spatialDirection, PiLp.smul_apply, PiLp.sub_apply]
  have hzero := firstDerivative_flat_face function point hpoint hsmooth hmaximum
    tangential htangential
  change fderiv ℝ function point (vector - vector 0 • spatialDirection 0) = 0 at hzero
  rw [map_sub, map_smul, smul_eq_mul] at hzero
  linarith

end

end JSPPenrose
