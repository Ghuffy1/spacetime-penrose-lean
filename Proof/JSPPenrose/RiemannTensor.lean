module

public import JSPPenrose.IntrinsicCurvature
public import JSPPenrose.IntrinsicContractions

/-!
The pointwise Riemann tensor obtained from the metric connection. Its three
tangent-vector arguments are linear and its evaluation agrees with curvature
on arbitrary smooth local vector fields.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

private theorem smooth_extension {x : M} (v : SpatialTangent x) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (extend SpatialPoint v y)) x :=
  contMDiffAt_extend (𝓡∂ 3) SpatialPoint v

theorem riemannValue_add_first (data : SmoothInitialData M) (x : M)
    (u u' v w : SpatialTangent x) :
    data.riemannValue x (u + u') v w =
      data.riemannValue x u v w + data.riemannValue x u' v w := by
  have h := data.riemannValue_eq ((smooth_extension u).add_section (smooth_extension u'))
    (smooth_extension v) (smooth_extension w)
  simp only [Pi.add_apply, extend_apply_self] at h
  rw [h, data.curvatureOnFields_add_left
    (smooth_extension u) (smooth_extension u') (smooth_extension w)]
  rfl

theorem riemannValue_smul_first (data : SmoothInitialData M) (x : M)
    (c : ℝ) (u v w : SpatialTangent x) :
    data.riemannValue x (c • u) v w = c • data.riemannValue x u v w := by
  have h := data.riemannValue_eq
    ((show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => c) x from contMDiffAt_const).smul_section
      (smooth_extension u)) (smooth_extension v) (smooth_extension w)
  simp only [Pi.smul_apply', extend_apply_self] at h
  rw [h, data.curvatureOnFields_smul_left mdifferentiableAt_const
    (smooth_extension u) (smooth_extension w)]
  rfl

theorem riemannValue_add_middle (data : SmoothInitialData M) (x : M)
    (u v v' w : SpatialTangent x) :
    data.riemannValue x u (v + v') w =
      data.riemannValue x u v w + data.riemannValue x u v' w := by
  have h := data.riemannValue_eq (smooth_extension u)
    ((smooth_extension v).add_section (smooth_extension v')) (smooth_extension w)
  simp only [Pi.add_apply, extend_apply_self] at h
  rw [h, data.curvatureOnFields_add_middle
    (smooth_extension v) (smooth_extension v') (smooth_extension w)]
  rfl

theorem riemannValue_smul_middle (data : SmoothInitialData M) (x : M)
    (c : ℝ) (u v w : SpatialTangent x) :
    data.riemannValue x u (c • v) w = c • data.riemannValue x u v w := by
  have h := data.riemannValue_eq (smooth_extension u)
    ((show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => c) x from contMDiffAt_const).smul_section
      (smooth_extension v)) (smooth_extension w)
  simp only [Pi.smul_apply', extend_apply_self] at h
  rw [h, data.curvatureOnFields_smul_middle mdifferentiableAt_const
    (smooth_extension v) (smooth_extension w)]
  rfl

theorem riemannValue_bianchi (data : SmoothInitialData M) (x : M)
    (u v w : SpatialTangent x) :
    data.riemannValue x u v w + data.riemannValue x v w u + data.riemannValue x w u v = 0 :=
  data.curvatureOnFields_bianchi (smooth_extension u) (smooth_extension v) (smooth_extension w)

theorem riemannValue_add_last (data : SmoothInitialData M) (x : M)
    (u v w w' : SpatialTangent x) :
    data.riemannValue x u v (w + w') =
      data.riemannValue x u v w + data.riemannValue x u v w' := by
  have hsum := data.riemannValue_bianchi x u v (w + w')
  rw [data.riemannValue_add_middle, data.riemannValue_add_first] at hsum
  have hleft := data.riemannValue_bianchi x u v w
  have hright := data.riemannValue_bianchi x u v w'
  have hsum' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hsum)
  have hleft' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hleft)
  have hright' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hright)
  rw [hsum', hleft', hright']
  abel

theorem riemannValue_smul_last (data : SmoothInitialData M) (x : M)
    (c : ℝ) (u v w : SpatialTangent x) :
    data.riemannValue x u v (c • w) = c • data.riemannValue x u v w := by
  have hscaled := data.riemannValue_bianchi x u v (c • w)
  rw [data.riemannValue_smul_middle, data.riemannValue_smul_first] at hscaled
  have horiginal := data.riemannValue_bianchi x u v w
  have hscaled' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hscaled)
  have horiginal' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using horiginal)
  rw [hscaled', horiginal']
  simp only [smul_add, smul_neg, neg_add_rev]

/-- The intrinsic curvature tensor as a continuous trilinear map. -/
def riemannTensor (data : SmoothInitialData M) (x : M) :
    SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] SpatialTangent x :=
  let third (u v : SpatialTangent x) : SpatialTangent x →L[ℝ] SpatialTangent x :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := SpatialTangent x) (F' := SpatialTangent x) {
      toFun := data.riemannValue x u v
      map_add' := data.riemannValue_add_last x u v
      map_smul' := fun c w => data.riemannValue_smul_last x c u v w
    }
  let second (u : SpatialTangent x) : SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] SpatialTangent x :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := SpatialTangent x)
      (F' := SpatialTangent x →L[ℝ] SpatialTangent x) {
        toFun := third u
        map_add' := fun v v' => by
          ext w
          exact data.riemannValue_add_middle x u v v' w
        map_smul' := fun c v => by
          ext w
          exact data.riemannValue_smul_middle x c u v w
      }
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := SpatialTangent x)
    (F' := SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] SpatialTangent x) {
      toFun := second
      map_add' := fun u u' => by
        ext v w
        exact data.riemannValue_add_first x u u' v w
      map_smul' := fun c u => by
        ext v w
        exact data.riemannValue_smul_first x c u v w
    }

@[simp] theorem riemannTensor_apply (data : SmoothInitialData M) (x : M)
    (u v w : SpatialTangent x) : data.riemannTensor x u v w = data.riemannValue x u v w := rfl

theorem riemannTensor_eq (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.riemannTensor x (X x) (Y x) (Z x) = data.curvatureOnFields X Y Z x :=
  data.riemannValue_eq hX hY hZ

end SmoothInitialData

end

end JSPPenrose
