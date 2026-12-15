module

public import JSPPenrose.ConformalSurfaceConnection

/-!
Conformal transformation of unit normals, tangential traces and both null
expansions. The construction also applies to normals with local smooth
extensions, as used for the original boundary and enclosing surfaces.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem conformal_isUnitNormalAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : S)
    {normal : SpatialTangent (surface.map point)} (hnormal : surface.IsUnitNormalAt data point normal) :
    surface.IsUnitNormalAt (data.conformal factor hsmooth hpositive) point
      ((factor (surface.map point) ^ 2)⁻¹ • normal) := by
  constructor
  · rw [data.conformal_metric_inner]
    simp only [map_smul, smul_apply, smul_eq_mul, hnormal.1]
    field_simp [(hpositive (surface.map point)).ne']
  · intro vector
    rw [data.conformal_metric_inner]
    simp only [map_smul, smul_apply, smul_eq_mul, hnormal.2, mul_zero]

theorem conformal_tangentialTrace (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : S)
    (normal : SpatialTangent (surface.map point)) :
    surface.tangentialTrace (data.conformal factor hsmooth hpositive) point
        ((factor (surface.map point) ^ 2)⁻¹ • normal) =
      (factor (surface.map point) ^ 2)⁻¹ * surface.tangentialTrace data point normal := by
  rw [surface.tangentialTrace_eq, surface.tangentialTrace_eq,
    data.conformal_trace_secondFundamentalForm, data.conformal_secondFundamentalForm]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(hpositive (surface.map point)).ne']

theorem conformal_nullExpansion (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (sign : HorizonSign)
    (normal : SpatialVectorField M) (point : S)
    (hnormal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) (surface.map point)) :
    surface.nullExpansion (data.conformal factor hsmooth hpositive) sign
        (fun x => (factor x ^ 2)⁻¹ • normal x) point =
      (factor (surface.map point) ^ 2)⁻¹ * surface.nullExpansion data sign normal point +
        (4 * (factor (surface.map point) ^ 3)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal (surface.map point)) := by
  change JSPPenrose.nullExpansion sign
    (surface.meanCurvature (data.conformal factor hsmooth hpositive)
      (fun x => (factor x ^ 2)⁻¹ • normal x) point)
    (surface.tangentialTrace (data.conformal factor hsmooth hpositive) point
      ((factor (surface.map point) ^ 2)⁻¹ • normal (surface.map point))) = _
  rw [surface.conformal_meanCurvature data factor hsmooth hpositive normal point hnormal,
    surface.conformal_tangentialTrace data factor hsmooth hpositive]
  simp only [nullExpansion, JSPPenrose.nullExpansion]
  ring

namespace UnitNormalField

variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def conformal (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) :
    surface.UnitNormalField (data.conformal factor hsmooth hpositive) where
  value point := (factor (surface.map point) ^ 2)⁻¹ • normal.value point
  isUnitNormal point := surface.conformal_isUnitNormalAt data factor hsmooth hpositive point
    (normal.isUnitNormal point)
  exists_extension point := by
    refine ⟨fun x => (factor x ^ 2)⁻¹ • normal.extension point x, ?_, ?_⟩
    · exact (((hsmooth.pow 2).contMDiffAt (x := surface.map point)).inv₀
        (pow_ne_zero _ (hpositive (surface.map point)).ne')).smul_section
        (normal.extension_smooth point)
    · filter_upwards [normal.extension_agrees point] with p hp
      rw [hp]

theorem conformal_value (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : S) :
    (normal.conformal factor hsmooth hpositive).value point =
      (factor (surface.map point) ^ 2)⁻¹ • normal.value point := rfl

theorem conformal_meanCurvature (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : S) :
    (normal.conformal factor hsmooth hpositive).meanCurvature point =
      (factor (surface.map point) ^ 2)⁻¹ * normal.meanCurvature point +
        (4 * (factor (surface.map point) ^ 3)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal.value point) := by
  have hsmoothExtension := (((hsmooth.pow 2).contMDiffAt (x := surface.map point)).inv₀
    (pow_ne_zero _ (hpositive (surface.map point)).ne')).smul_section
    (normal.extension_smooth point)
  have hagrees : ∀ᶠ p in 𝓝 point,
      (factor (surface.map p) ^ 2)⁻¹ • normal.extension point (surface.map p) =
        (normal.conformal factor hsmooth hpositive).value p := by
    filter_upwards [normal.extension_agrees point] with p hp
    rw [hp, conformal_value]
  rw [(normal.conformal factor hsmooth hpositive).meanCurvature_eq_of_extension point
    (fun x => (factor x ^ 2)⁻¹ • normal.extension point x)
    (hsmoothExtension.mdifferentiableAt (by simp)) hagrees,
    surface.conformal_meanCurvature data factor hsmooth hpositive (normal.extension point) point
      ((normal.extension_smooth point).mdifferentiableAt (by simp)), normal.extension_value]
  rfl

theorem conformal_nullExpansion (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (sign : HorizonSign) (point : S) :
    (normal.conformal factor hsmooth hpositive).nullExpansion sign point =
      (factor (surface.map point) ^ 2)⁻¹ * normal.nullExpansion sign point +
        (4 * (factor (surface.map point) ^ 3)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal.value point) := by
  unfold UnitNormalField.nullExpansion
  rw [normal.conformal_meanCurvature, conformal_value, surface.conformal_tangentialTrace]
  unfold JSPPenrose.nullExpansion
  ring

theorem conformal_nullExpansion_weighted (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (sign : HorizonSign) (point : S) :
    factor (surface.map point) ^ 3 *
        (normal.conformal factor hsmooth hpositive).nullExpansion sign point =
      factor (surface.map point) * normal.nullExpansion sign point +
        4 * mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal.value point) := by
  rw [normal.conformal_nullExpansion]
  field_simp [(hpositive (surface.map point)).ne']

theorem conformal_marginal_iff (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (sign : HorizonSign) (point : S) :
    (normal.conformal factor hsmooth hpositive).nullExpansion sign point = 0 ↔
      factor (surface.map point) * normal.nullExpansion sign point +
        4 * mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal.value point) = 0 := by
  rw [← normal.conformal_nullExpansion_weighted factor hsmooth hpositive sign point]
  simp only [mul_eq_zero, pow_ne_zero 3 (hpositive (surface.map point)).ne', false_or]

theorem conformal_weaklyTrapped_iff (normal : surface.UnitNormalField data) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (sign : HorizonSign) (point : S) :
    (normal.conformal factor hsmooth hpositive).nullExpansion sign point ≤ 0 ↔
      factor (surface.map point) * normal.nullExpansion sign point +
        4 * mvfderiv (I := 𝓡∂ 3) factor (surface.map point) (normal.value point) ≤ 0 := by
  rw [← normal.conformal_nullExpansion_weighted factor hsmooth hpositive sign point]
  simpa only [mul_zero] using
    (mul_le_mul_iff_right₀ (pow_pos (hpositive (surface.map point)) 3)
      (b := (normal.conformal factor hsmooth hpositive).nullExpansion sign point) (c := 0)).symm

end UnitNormalField

end

end JSPPenrose.EmbeddedSurface
