module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import EllipticPdes.Sobolev.GraphIsometry

/-! An actual volume-preserving orthogonal map aligns any unit axial direction. -/

@[expose] public section

noncomputable section

namespace JSPPenrose

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

def axisAligningIsometry (axis : SpatialPoint) : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint :=
  (ℝ ∙ (spatialDirection 0 - axis))ᗮ.reflection

theorem axisAligningIsometry_apply (axis : SpatialPoint) (haxis : ‖axis‖ = 1) :
    axisAligningIsometry axis (spatialDirection 0) = axis := by
  apply Submodule.reflection_sub
  simpa only [spatialDirection, PiLp.norm_single, Real.norm_eq_abs, abs_one] using haxis.symm

theorem axisAligningIsometry_symm_apply (axis : SpatialPoint) (haxis : ‖axis‖ = 1) :
    (axisAligningIsometry axis).symm axis = spatialDirection 0 := by
  calc
    (axisAligningIsometry axis).symm axis =
        (axisAligningIsometry axis).symm (axisAligningIsometry axis (spatialDirection 0)) :=
      congrArg (axisAligningIsometry axis).symm (axisAligningIsometry_apply axis haxis).symm
    _ = spatialDirection 0 := (axisAligningIsometry axis).symm_apply_apply _

theorem linear_isometry_preserves_ball_integral
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (center : SpatialPoint) (radius : ℝ) :
    (∫ point in ball center radius, function (equivalence point)) =
      ∫ point in ball (equivalence center) radius, function point := by
  have h := equivalence.measurePreserving.setIntegral_preimage_emb
    equivalence.toHomeomorph.measurableEmbedding function (ball (equivalence center) radius)
  simpa only [equivalence.preimage_ball, equivalence.symm_apply_apply] using h

theorem axisAligningIsometry_preserves_ball_integral
    (axis : SpatialPoint) (function : SpatialPoint → ℝ) (radius : ℝ) :
    (∫ point in ball (0 : SpatialPoint) radius, function (axisAligningIsometry axis point)) =
      ∫ point in ball (0 : SpatialPoint) radius, function point := by
  simpa only [map_zero] using linear_isometry_preserves_ball_integral
    (axisAligningIsometry axis) function 0 radius

theorem axisAligningIsometry_direction_component
    (axis vector : SpatialPoint) (haxis : ‖axis‖ = 1) :
    ⟪(axisAligningIsometry axis).symm vector, spatialDirection 0⟫ = ⟪vector, axis⟫ := by
  have h := (axisAligningIsometry axis).inner_map_map
    ((axisAligningIsometry axis).symm vector) (spatialDirection 0)
  simpa only [LinearIsometryEquiv.apply_symm_apply, axisAligningIsometry_apply axis haxis] using h.symm

theorem linear_isometry_gradient_pullback
    (equivalence : SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    gradient (function ∘ equivalence) point =
      equivalence.symm (gradient function (equivalence point)) := by
  simpa only [LinearIsometryEquiv.symm_symm] using
    EllipticPdes.gradient_comp_symm equivalence.symm hfunction point

theorem axisAligningIsometry_gradient_component
    (axis : SpatialPoint) (haxis : ‖axis‖ = 1)
    (function : SpatialPoint → ℝ) (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (point : SpatialPoint) :
    ⟪gradient (function ∘ axisAligningIsometry axis) point, spatialDirection 0⟫ =
      ⟪gradient function (axisAligningIsometry axis point), axis⟫ := by
  rw [linear_isometry_gradient_pullback _ _ hfunction]
  exact axisAligningIsometry_direction_component axis _ haxis

end JSPPenrose
