module

public import JSPPenrose.SurfaceNormalIndependence

/-!
Unit normals described by local smooth ambient extensions. Mean curvature is
independent of the selected local extension, so a global ambient extension is
unnecessary for defining the expansion of a two-sided surface.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

structure UnitNormalField (surface : EmbeddedSurface M S) (data : SmoothInitialData M) where
  value : ∀ point : S, SpatialTangent (surface.map point)
  isUnitNormal : ∀ point : S, surface.IsUnitNormalAt data point (value point)
  exists_extension : ∀ point : S, ∃ extension : SpatialVectorField M,
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (extension x)) (surface.map point) ∧
    ∀ᶠ p in 𝓝 point, extension (surface.map p) = value p

namespace UnitNormalField

variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def extension (normal : surface.UnitNormalField data) (point : S) : SpatialVectorField M :=
  Classical.choose (normal.exists_extension point)

theorem extension_smooth (normal : surface.UnitNormalField data) (point : S) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (normal.extension point x)) (surface.map point) :=
  (Classical.choose_spec (normal.exists_extension point)).1

theorem extension_agrees (normal : surface.UnitNormalField data) (point : S) :
    ∀ᶠ p in 𝓝 point, normal.extension point (surface.map p) = normal.value p :=
  (Classical.choose_spec (normal.exists_extension point)).2

theorem extension_value (normal : surface.UnitNormalField data) (point : S) :
    normal.extension point (surface.map point) = normal.value point :=
  (normal.extension_agrees point).self_of_nhds

def ofAmbient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (hnormal : surface.IsUnitNormalField data normal) :
    surface.UnitNormalField data where
  value point := normal (surface.map point)
  isUnitNormal := hnormal.2
  exists_extension _point := ⟨normal, hnormal.1.contMDiffAt, Eventually.of_forall fun _ => rfl⟩

def meanCurvature (normal : surface.UnitNormalField data) (point : S) : ℝ :=
  surface.meanCurvature data (normal.extension point) point

theorem meanCurvature_eq_of_extension (normal : surface.UnitNormalField data) (point : S)
    (extension : SpatialVectorField M)
    (hsmooth : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (extension x)) (surface.map point))
    (hagrees : ∀ᶠ p in 𝓝 point, extension (surface.map p) = normal.value p) :
    normal.meanCurvature point = surface.meanCurvature data extension point := by
  apply surface.meanCurvature_eq_of_eventuallyEq_on_surface data point
    ((normal.extension_smooth point).mdifferentiableAt (by simp)) hsmooth
  · filter_upwards [normal.extension_agrees point, hagrees] with p hp hq
    exact hp.trans hq.symm
  · rw [hagrees.self_of_nhds]
    exact normal.isUnitNormal point

def nullExpansion (normal : surface.UnitNormalField data) (sign : HorizonSign) (point : S) : ℝ :=
  JSPPenrose.nullExpansion sign (normal.meanCurvature point)
    (surface.tangentialTrace data point (normal.value point))

theorem nullExpansion_eq_of_extension (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) (extension : SpatialVectorField M)
    (hsmooth : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (extension x)) (surface.map point))
    (hagrees : ∀ᶠ p in 𝓝 point, extension (surface.map p) = normal.value p) :
    normal.nullExpansion sign point = surface.nullExpansion data sign extension point := by
  rw [nullExpansion, normal.meanCurvature_eq_of_extension point extension hsmooth hagrees]
  unfold EmbeddedSurface.nullExpansion
  rw [hagrees.self_of_nhds]

def timeReverse (normal : surface.UnitNormalField data) : surface.UnitNormalField data.timeReverse where
  value := normal.value
  isUnitNormal := normal.isUnitNormal
  exists_extension := normal.exists_extension

theorem meanCurvature_timeReverse (normal : surface.UnitNormalField data) (point : S) :
    normal.timeReverse.meanCurvature point = normal.meanCurvature point := by
  rw [normal.timeReverse.meanCurvature_eq_of_extension point (normal.extension point)
    ((normal.extension_smooth point).mdifferentiableAt (by simp)) (normal.extension_agrees point)]
  rfl

theorem nullExpansion_timeReverse (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    normal.timeReverse.nullExpansion sign.opposite point = normal.nullExpansion sign point := by
  unfold nullExpansion
  rw [normal.meanCurvature_timeReverse, surface.tangentialTrace_timeReverse]
  exact JSPPenrose.nullExpansion_timeReversal sign _ _

end UnitNormalField

end

end JSPPenrose.EmbeddedSurface
