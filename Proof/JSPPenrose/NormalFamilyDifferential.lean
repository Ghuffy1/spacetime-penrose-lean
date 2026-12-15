module

public import JSPPenrose.NormalTransverseLinear

/-!
The actual differential of a jointly smooth normal deformation is
invertible along the zero slice when the prescribed speed is nonzero.
The time and surface components are derived from the two exact slices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem normal_family_differential_isInvertible (normal : surface.UnitNormalField data)
    (family : ℝ × S → M) (speed : S → ℝ)
    (hzero : ∀ point, family (0, point) = surface.map point)
    (point : S) (hspeed : speed point ≠ 0)
    (hsmooth : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) family (0, point))
    (hvelocity : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => family (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point))) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) family (0, point)).IsInvertible := by
  let derivative := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) family (0, point)
  have htimePath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun parameter : ℝ => (parameter, point)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] SurfaceTangent point)) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const point (0 : ℝ))
  have htimeChain := hsmooth.hasMFDerivAt.comp 0 htimePath
  have htime : derivative (1, 0) = speed point • normal.value point := by
    have hequal := hasMFDerivAt_unique htimeChain hvelocity
    have h := congrArg (fun linear : ℝ →L[ℝ] SpatialTangent (surface.map point) =>
      linear (1 : ℝ)) hequal
    change derivative (1, 0) = (1 : ℝ) • (speed point • normal.value point) at h
    simpa only [one_smul] using h
  have hspacePath : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun other : S => ((0 : ℝ), other)) point
      ((0 : SurfaceTangent point →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (SurfaceTangent point))) :=
    (hasMFDerivAt_const (0 : ℝ) point).prodMk (hasMFDerivAt_id point)
  have hspaceChain := hsmooth.hasMFDerivAt.comp point hspacePath
  change HasMFDerivAt (𝓡 2) (𝓡∂ 3)
    (fun other : S => family (0, other)) point
    (derivative.comp ((0 : SurfaceTangent point →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ (SurfaceTangent point)))) at hspaceChain
  have hzeroFunction : (fun other : S => family (0, other)) = surface.map := funext hzero
  rw [hzeroFunction] at hspaceChain
  have hspace : ∀ vector, derivative (0, vector) = surface.differential point vector := by
    intro vector
    have hequal := hasMFDerivAt_unique hspaceChain
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp) |>.hasMFDerivAt)
    have h := congrArg (fun linear : SurfaceTangent point →L[ℝ] SpatialTangent (surface.map point) =>
      linear vector) hequal
    change derivative (0, vector) = surface.differential point vector at h
    exact h
  exact normal.isInvertible_transverse_differential point (speed point) hspeed derivative htime hspace

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
