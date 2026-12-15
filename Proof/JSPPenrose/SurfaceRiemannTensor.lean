module

public import JSPPenrose.SurfaceIntrinsicCurvature
public import JSPPenrose.IntrinsicContractions

/-!
The actual Riemann curvature of the induced surface metric, bundled as a
continuous trilinear map on the surface tangent spaces.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

namespace EmbeddedSurface

private theorem smooth_extension {x : S} (v : SurfaceTangent x) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (extend SurfacePoint v y)) x :=
  contMDiffAt_extend (𝓡 2) SurfacePoint v

theorem surfaceRiemannValue_add_first (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (u u' v w : SurfaceTangent x) :
    surface.surfaceRiemannValue data x (u + u') v w =
      surface.surfaceRiemannValue data x u v w + surface.surfaceRiemannValue data x u' v w := by
  have h := surface.surfaceRiemannValue_eq data ((smooth_extension u).add_section (smooth_extension u'))
    (smooth_extension v) (smooth_extension w)
  simp only [Pi.add_apply, extend_apply_self] at h
  rw [h, surface.surfaceCurvatureOnFields_add_left data
    (smooth_extension u) (smooth_extension u') (smooth_extension w)]
  rfl

theorem surfaceRiemannValue_smul_first (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (c : ℝ) (u v w : SurfaceTangent x) :
    surface.surfaceRiemannValue data x (c • u) v w = c • surface.surfaceRiemannValue data x u v w := by
  have h := surface.surfaceRiemannValue_eq data
    ((show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => c) x from contMDiffAt_const).smul_section
      (smooth_extension u)) (smooth_extension v) (smooth_extension w)
  simp only [Pi.smul_apply', extend_apply_self] at h
  rw [h, surface.surfaceCurvatureOnFields_smul_left data mdifferentiableAt_const
    (smooth_extension u) (smooth_extension w)]
  rfl

theorem surfaceRiemannValue_add_middle (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (u v v' w : SurfaceTangent x) :
    surface.surfaceRiemannValue data x u (v + v') w =
      surface.surfaceRiemannValue data x u v w + surface.surfaceRiemannValue data x u v' w := by
  have h := surface.surfaceRiemannValue_eq data (smooth_extension u)
    ((smooth_extension v).add_section (smooth_extension v')) (smooth_extension w)
  simp only [Pi.add_apply, extend_apply_self] at h
  rw [h, surface.surfaceCurvatureOnFields_add_middle data
    (smooth_extension v) (smooth_extension v') (smooth_extension w)]
  rfl

theorem surfaceRiemannValue_smul_middle (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (c : ℝ) (u v w : SurfaceTangent x) :
    surface.surfaceRiemannValue data x u (c • v) w = c • surface.surfaceRiemannValue data x u v w := by
  have h := surface.surfaceRiemannValue_eq data (smooth_extension u)
    ((show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => c) x from contMDiffAt_const).smul_section
      (smooth_extension v)) (smooth_extension w)
  simp only [Pi.smul_apply', extend_apply_self] at h
  rw [h, surface.surfaceCurvatureOnFields_smul_middle data mdifferentiableAt_const
    (smooth_extension v) (smooth_extension w)]
  rfl

theorem surfaceRiemannValue_bianchi (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (u v w : SurfaceTangent x) :
    surface.surfaceRiemannValue data x u v w + surface.surfaceRiemannValue data x v w u + surface.surfaceRiemannValue data x w u v = 0 :=
  surface.surfaceCurvatureOnFields_bianchi data (smooth_extension u) (smooth_extension v) (smooth_extension w)

theorem surfaceRiemannValue_add_last (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (u v w w' : SurfaceTangent x) :
    surface.surfaceRiemannValue data x u v (w + w') =
      surface.surfaceRiemannValue data x u v w + surface.surfaceRiemannValue data x u v w' := by
  have hsum := surface.surfaceRiemannValue_bianchi data x u v (w + w')
  rw [surface.surfaceRiemannValue_add_middle data, surface.surfaceRiemannValue_add_first data] at hsum
  have hleft := surface.surfaceRiemannValue_bianchi data x u v w
  have hright := surface.surfaceRiemannValue_bianchi data x u v w'
  have hsum' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hsum)
  have hleft' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hleft)
  have hright' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hright)
  rw [hsum', hleft', hright']
  abel

theorem surfaceRiemannValue_smul_last (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (c : ℝ) (u v w : SurfaceTangent x) :
    surface.surfaceRiemannValue data x u v (c • w) = c • surface.surfaceRiemannValue data x u v w := by
  have hscaled := surface.surfaceRiemannValue_bianchi data x u v (c • w)
  rw [surface.surfaceRiemannValue_smul_middle data, surface.surfaceRiemannValue_smul_first data] at hscaled
  have horiginal := surface.surfaceRiemannValue_bianchi data x u v w
  have hscaled' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hscaled)
  have horiginal' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using horiginal)
  rw [hscaled', horiginal']
  simp only [smul_add, smul_neg, neg_add_rev]

/-- The intrinsic curvature tensor as a continuous trilinear map. -/
def surfaceRiemannTensor (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) :
    SurfaceTangent x →L[ℝ] SurfaceTangent x →L[ℝ] SurfaceTangent x →L[ℝ] SurfaceTangent x :=
  let third (u v : SurfaceTangent x) : SurfaceTangent x →L[ℝ] SurfaceTangent x :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := SurfaceTangent x) (F' := SurfaceTangent x) {
      toFun := surface.surfaceRiemannValue data x u v
      map_add' := surface.surfaceRiemannValue_add_last data x u v
      map_smul' := fun c w => surface.surfaceRiemannValue_smul_last data x c u v w
    }
  let second (u : SurfaceTangent x) : SurfaceTangent x →L[ℝ] SurfaceTangent x →L[ℝ] SurfaceTangent x :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := SurfaceTangent x)
      (F' := SurfaceTangent x →L[ℝ] SurfaceTangent x) {
        toFun := third u
        map_add' := fun v v' => by
          ext w
          exact surface.surfaceRiemannValue_add_middle data x u v v' w
        map_smul' := fun c v => by
          ext w
          exact surface.surfaceRiemannValue_smul_middle data x c u v w
      }
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := SurfaceTangent x)
    (F' := SurfaceTangent x →L[ℝ] SurfaceTangent x →L[ℝ] SurfaceTangent x) {
      toFun := second
      map_add' := fun u u' => by
        ext v w
        exact surface.surfaceRiemannValue_add_first data x u u' v w
      map_smul' := fun c u => by
        ext v w
        exact surface.surfaceRiemannValue_smul_first data x c u v w
    }

@[simp] theorem surfaceRiemannTensor_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (u v w : SurfaceTangent x) : surface.surfaceRiemannTensor data x u v w = surface.surfaceRiemannValue data x u v w := rfl

theorem surfaceRiemannTensor_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Z : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceRiemannTensor data x (X x) (Y x) (Z x) = surface.surfaceCurvatureOnFields data X Y Z x :=
  surface.surfaceRiemannValue_eq data hX hY hZ

@[simp] theorem surfaceRiemannTensor_self (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) (first last : SurfaceTangent point) :
    surface.surfaceRiemannTensor data point first first last = 0 := by
  change surface.surfaceCurvatureOnFields data (extend SurfacePoint first)
    (extend SurfacePoint first) (extend SurfacePoint last) point = 0
  rw [surface.surfaceCurvatureOnFields_self data]
  rfl

theorem surfaceRiemannTensor_swap (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) (first second last : SurfaceTangent point) :
    surface.surfaceRiemannTensor data point second first last =
      -surface.surfaceRiemannTensor data point first second last := by
  change surface.surfaceCurvatureOnFields data (extend SurfacePoint second)
    (extend SurfacePoint first) (extend SurfacePoint last) point = _
  rw [surface.surfaceCurvatureOnFields_swap data]
  rfl

end EmbeddedSurface

end

end JSPPenrose
