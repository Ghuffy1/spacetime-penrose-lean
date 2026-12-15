module

public import JSPPenrose.MetricAreaComparison

/-!
Uniform bounds for a conformal factor compare each smooth surface area
and the infimum over all smooth enclosing surfaces.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

namespace SmoothClosedSurface

theorem realArea_conformal_le (surface : SmoothClosedSurface M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (upper : ℝ) (hupper : 0 < upper)
    (hbound : ∀ point, factor point ≤ upper) :
    surface.realArea (data.conformal factor hsmooth hpositive) ≤ upper ^ 4 * surface.realArea data := by
  have h := surface.realArea_le_of_riemannianEDist_le (data.conformal factor hsmooth hpositive)
    data (upper ^ 2) (sq_nonneg upper)
    (data.conformal_riemannianEDist_upper factor hsmooth hpositive upper hupper hbound)
  convert h using 1
  ring

theorem realArea_le_conformal (surface : SmoothClosedSurface M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (lower : ℝ) (hlower : 0 < lower)
    (hbound : ∀ point, lower ≤ factor point) :
    lower ^ 4 * surface.realArea data ≤ surface.realArea (data.conformal factor hsmooth hpositive) := by
  have h := surface.realArea_le_of_riemannianEDist_le data (data.conformal factor hsmooth hpositive)
    ((lower ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg lower))
    (data.conformal_riemannianEDist_lower factor hsmooth hpositive lower hlower hbound)
  calc
    _ ≤ lower ^ 4 * (((lower ^ 2)⁻¹) ^ 2 * surface.realArea (data.conformal factor hsmooth hpositive)) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hlower.le 4)
    _ = _ := by field_simp [hlower.ne']

end SmoothClosedSurface

namespace SmoothInitialData

theorem minimumSmoothEnclosingArea_comparison (first second : SmoothInitialData M)
    (factor : ℝ) (hfactor : 0 < factor)
    (harea : ∀ surface : SmoothClosedSurface M, surface.realArea first ≤ factor * surface.realArea second) :
    first.minimumSmoothEnclosingArea ≤ factor * second.minimumSmoothEnclosingArea := by
  apply JSPPenrose.minimumEnclosingArea_comparison hfactor
    (fun surface _ => surface.realArea_nonneg first) second.smoothEnclosingSurfaces_nonempty
  intro surface hsurface
  exact ⟨surface, hsurface, harea surface⟩

theorem minimumSmoothEnclosingArea_conformal_le (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (upper : ℝ) (hupper : 0 < upper)
    (hbound : ∀ point, factor point ≤ upper) :
    (data.conformal factor hsmooth hpositive).minimumSmoothEnclosingArea ≤
      upper ^ 4 * data.minimumSmoothEnclosingArea :=
  (data.conformal factor hsmooth hpositive).minimumSmoothEnclosingArea_comparison data
    (upper ^ 4) (pow_pos hupper 4)
    (fun surface => surface.realArea_conformal_le data factor hsmooth hpositive upper hupper hbound)

theorem minimumSmoothEnclosingArea_le_conformal (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (lower : ℝ) (hlower : 0 < lower)
    (hbound : ∀ point, lower ≤ factor point) :
    lower ^ 4 * data.minimumSmoothEnclosingArea ≤
      (data.conformal factor hsmooth hpositive).minimumSmoothEnclosingArea := by
  let transformed := data.conformal factor hsmooth hpositive
  change lower ^ 4 * data.minimumSmoothEnclosingArea ≤
    sInf (JSPPenrose.enclosingAreas transformed.smoothEnclosingSurfaces (fun surface => surface.realArea transformed))
  apply le_csInf (transformed.smoothEnclosingSurfaces_nonempty.image _)
  rintro value ⟨surface, hsurface, rfl⟩
  exact (mul_le_mul_of_nonneg_left (data.minimumSmoothEnclosingArea_le surface hsurface)
    (pow_nonneg hlower.le 4)).trans
      (surface.realArea_le_conformal data factor hsmooth hpositive lower hlower hbound)

theorem minimumSmoothEnclosingArea_mono_conformal (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (hbound : ∀ point, 1 ≤ factor point) :
    data.minimumSmoothEnclosingArea ≤ (data.conformal factor hsmooth hpositive).minimumSmoothEnclosingArea := by
  simpa only [one_pow, one_mul] using
    data.minimumSmoothEnclosingArea_le_conformal factor hsmooth hpositive 1 (by norm_num) hbound

end SmoothInitialData

end

end JSPPenrose
