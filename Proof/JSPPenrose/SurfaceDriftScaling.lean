module

public import JSPPenrose.SurfaceGroundState

/-!
Constant scaling of the actual surface scalar drift operator. This cancels the
small constant lapse scale in the collar operator ratio.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem surfaceGradient_const_smul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scale : ℝ) (function : S → ℝ) {point : S}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point) :
    surface.surfaceGradient data (scale • function) point =
      scale • surface.surfaceGradient data function point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hderivative : mvfderiv (I := 𝓡 2) (scale • function) point =
      scale • mvfderiv (I := 𝓡 2) function point := by
    change mvfderiv (I := 𝓡 2) ((fun _ : S => scale) * function) point = _
    rw [mvfderiv_mul mdifferentiableAt_const hfunction]
    simp only [mvfderiv_const, smul_zero, add_zero]
  change (InnerProductSpace.toDual ℝ (SurfaceTangent point)).symm
      (mvfderiv (I := 𝓡 2) (scale • function) point) =
    scale • (InnerProductSpace.toDual ℝ (SurfaceTangent point)).symm
      (mvfderiv (I := 𝓡 2) function point)
  rw [hderivative]
  exact map_smul _ _ _

theorem surfaceLaplacian_const_smul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (scale : ℝ) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) (point : S) :
    surface.surfaceLaplacian data (scale • function) point =
      scale * surface.surfaceLaplacian data function point := by
  have hgradient : surface.surfaceGradient data (scale • function) =
      scale • surface.surfaceGradient data function := by
    funext other
    exact surface.surfaceGradient_const_smul data scale function
      ((hfunction.contMDiffAt (x := other)).mdifferentiableAt (by simp))
  change surface.surfaceDivergence data (surface.surfaceGradient data (scale • function)) point = _
  rw [hgradient]
  change surface.surfaceDivergence data
    ((fun _ : S => scale) • surface.surfaceGradient data function) point = _
  have h := surface.surfaceDivergence_smul data
    (function := fun _ : S => scale) (vectorField := surface.surfaceGradient data function)
    (point := point) mdifferentiableAt_const
    ((surface.surfaceGradient_smoothAt data (hfunction.contMDiffAt (x := point))).mdifferentiableAt (by simp))
  simpa only [mvfderiv_const, ContinuousLinearMap.zero_apply, add_zero, surfaceLaplacian] using h

theorem surfaceDriftOperator_const_smul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (scale : ℝ) (function : S → ℝ)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) (point : S) :
    surface.surfaceDriftOperator data potential field (scale • function) point =
      scale * surface.surfaceDriftOperator data potential field function point := by
  unfold surfaceDriftOperator
  rw [surface.surfaceLaplacian_const_smul data scale function hfunction point,
    surface.surfaceGradient_const_smul data scale function
      ((hfunction.contMDiffAt (x := point)).mdifferentiableAt (by simp)), map_smul]
  change -(scale * surface.surfaceLaplacian data function point) +
      2 * (scale * surface.inducedMetric data point (field point)
        (surface.surfaceGradient data function point)) +
      (potential point + surface.surfaceDivergence data field point -
        surface.inducedMetric data point (field point) (field point)) * (scale * function point) = _
  ring

theorem surfaceDriftOperator_scaled_ratio (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (scale : ℝ) (function : S → ℝ)
    (hscale : scale ≠ 0) (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (point : S) (hpositive : 0 < function point) :
    surface.surfaceDriftOperator data potential field (scale • function) point /
        (scale * function point) =
      surface.surfaceDriftOperator data potential field function point / function point := by
  rw [surface.surfaceDriftOperator_const_smul data potential field scale function hfunction point]
  field_simp [hscale, hpositive.ne']

end

end JSPPenrose.EmbeddedSurface
