module

public import JSPPenrose.PrescribedAmbientMotion
public import JSPPenrose.GlobalSurfaceFieldExtension
public import JSPPenrose.LocalSmoothScalarExtension

/-!
A prescribed smooth speed on a compact embedded interior surface is the
actual initial normal velocity of one globally defined, jointly smooth
ambient deformation. The deformation is obtained from finite compact
coordinate motions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem speed_value_smooth (normal : surface.UnitNormalField data)
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed) :
    ContMDiff (𝓡 2) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint (surface.map point) (speed point • normal.value point)) := by
  intro point
  obtain ⟨extension, hextension, _hcompact, hagrees⟩ :=
    surface.exists_global_smooth_local_scalar_extension speed hspeed point
  have hambient := hextension.contMDiffAt.smul_section (normal.extension_smooth point)
  have hcomposition := hambient.comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [hagrees, normal.extension_agrees point] with other hspeedEq hnormalEq
  change TotalSpace.mk' SpatialPoint (surface.map other) (speed other • normal.value other) =
    TotalSpace.mk' SpatialPoint (surface.map other)
      (extension (surface.map other) • normal.extension point (surface.map other))
  rw [hspeedEq, hnormalEq]

theorem exists_global_normal_motion (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed) :
    ∃ (radius : ℝ) (motionSet : Set M) (family : ℝ → M → M),
      0 < radius ∧ IsCompact motionSet ∧ family 0 = id ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
        (Function.uncurry family) (Ioo (-radius) radius ×ˢ univ) ∧
      (∀ parameter, |parameter| < radius →
        Topology.IsClosedEmbedding (family parameter) ∧
        ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (family parameter) point)) ∧
      (∀ parameter point, point ∉ motionSet → family parameter point = point) ∧
      ∀ point : S, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun parameter => family parameter (surface.map point)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) := by
  obtain ⟨field, hfield, _hfieldCompact, hfieldValue⟩ :=
    surface.exists_compact_smooth_ambient_extension
      (fun point => speed point • normal.value point) (normal.speed_value_smooth speed hspeed)
  obtain ⟨radius, motionSet, family, hradius, hmotionCompact, hzero, hjoint,
      hregular, hfixed, hvelocity⟩ :=
    exists_prescribed_ambient_motion (range surface.map) surface.compact_range
      (by rintro _ ⟨point, rfl⟩; exact hinterior point) field hfield
  refine ⟨radius, motionSet, family, hradius, hmotionCompact, hzero, hjoint,
    hregular, hfixed, ?_⟩
  intro point
  simpa only [hfieldValue] using hvelocity (surface.map point) ⟨point, rfl⟩

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
