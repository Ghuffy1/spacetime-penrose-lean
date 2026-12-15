module

public import JSPPenrose.SurfaceGroundState

/-! Additivity of the actual induced-surface Laplacian. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem surfaceDivergence_add_for_laplacian (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {first second : SurfaceVectorField S} {point : S}
    (hfirst : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun other => TotalSpace.mk' SurfacePoint other (first other)) point)
    (hsecond : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun other => TotalSpace.mk' SurfacePoint other (second other)) point) :
    surface.surfaceDivergence data (first + second) point =
      surface.surfaceDivergence data first point + surface.surfaceDivergence data second point := by
  have h := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.add hfirst hsecond
  change LinearMap.trace ℝ (SurfaceTangent point)
    (surface.surfaceConnection data (first + second) point).toLinearMap = _
  rw [h]
  change LinearMap.trace ℝ (SurfaceTangent point)
      ((surface.surfaceConnection data first point).toLinearMap +
        (surface.surfaceConnection data second point).toLinearMap) = _
  simp only [map_add, surfaceDivergence]

theorem surfaceLaplacian_add (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : S → ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second) (point : S) :
    surface.surfaceLaplacian data (first + second) point =
      surface.surfaceLaplacian data first point + surface.surfaceLaplacian data second point := by
  have hgradient : surface.surfaceGradient data (first + second) =
      surface.surfaceGradient data first + surface.surfaceGradient data second := by
    funext other
    exact surface.surfaceGradient_add data
      ((hfirst.contMDiffAt (x := other)).mdifferentiableAt (by simp))
      ((hsecond.contMDiffAt (x := other)).mdifferentiableAt (by simp))
  change surface.surfaceDivergence data (surface.surfaceGradient data (first + second)) point = _
  rw [hgradient]
  exact surface.surfaceDivergence_add_for_laplacian data
    ((surface.surfaceGradient_smoothAt data (hfirst.contMDiffAt (x := point))).mdifferentiableAt (by simp))
    ((surface.surfaceGradient_smoothAt data (hsecond.contMDiffAt (x := point))).mdifferentiableAt (by simp))

end

end JSPPenrose.EmbeddedSurface
