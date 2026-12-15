module

public import JSPPenrose.EmbeddedSurfaceArea

/-!
Equal induced metrics on two parametrizations of the same abstract
surface give exactly equal ambient areas on every measurable patch.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

variable {M N S : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance wallPatch0 : MeasurableSpace M := borel M
local instance wallPatch1 : BorelSpace M := ⟨rfl⟩
local instance wallPatch2 : MeasurableSpace N := borel N
local instance wallPatch3 : BorelSpace N := ⟨rfl⟩
local instance wallPatch4 : MeasurableSpace S := borel S
local instance wallPatch5 : BorelSpace S := ⟨rfl⟩

theorem wall_inducedRiemannianMetric_eq (first : EmbeddedSurface M S) (second : EmbeddedSurface N S)
    (firstData : SmoothInitialData M) (secondData : SmoothInitialData N)
    (hmetric : ∀ point left right,
      first.inducedMetric firstData point left right = second.inducedMetric secondData point left right) :
    (first.inducedSmoothRiemannianMetric firstData).toRiemannianMetric =
      (second.inducedSmoothRiemannianMetric secondData).toRiemannianMetric := by
  have hinner : (first.inducedSmoothRiemannianMetric firstData).inner =
      (second.inducedSmoothRiemannianMetric secondData).inner := by
    funext point
    ext left right
    exact hmetric point left right
  change first.inducedMetric firstData = second.inducedMetric secondData at hinner
  unfold ContMDiffRiemannianMetric.toRiemannianMetric
    ContMDiffRiemannianMetric.toContinuousRiemannianMetric
    ContinuousRiemannianMetric.toRiemannianMetric
  congr 1

theorem wall_inducedAreaMeasure_eq (first : EmbeddedSurface M S) (second : EmbeddedSurface N S)
    (firstData : SmoothInitialData M) (secondData : SmoothInitialData N)
    (hmetric : ∀ point left right,
      first.inducedMetric firstData point left right = second.inducedMetric secondData point left right) :
    first.inducedAreaMeasure firstData = second.inducedAreaMeasure secondData := by
  let firstMetric := first.inducedSmoothRiemannianMetric firstData
  let secondMetric := second.inducedSmoothRiemannianMetric secondData
  have hinner : firstMetric.inner = secondMetric.inner := by
    funext point
    ext left right
    exact hmetric point left right
  have metric_ext
      (left right : ContMDiffRiemannianMetric (𝓡 2) ∞ SurfacePoint (SurfaceTangent : S → Type _))
      (h : left.inner = right.inner) : left = right := by
    cases left
    cases right
    cases h
    rfl
  have hmetricEqual : firstMetric = secondMetric := metric_ext firstMetric secondMetric hinner
  let area : ContMDiffRiemannianMetric (𝓡 2) ∞ SurfacePoint (SurfaceTangent : S → Type _) →
      Measure S := fun metric => by
    letI : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
    letI : RiemannianBundle (SurfaceTangent : S → Type _) := ⟨metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle SurfacePoint (SurfaceTangent : S → Type _) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : EMetricSpace S := EMetricSpace.ofRiemannianMetric (𝓡 2) S
    exact GeometricMeasure.ofDimension 2 S
  change area firstMetric = area secondMetric
  exact congrArg area hmetricEqual

end

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {C N S : Type*}
  [TopologicalSpace C] [T2Space C] [ChartedSpace (EuclideanHalfSpace 3) C] [IsManifold (𝓡∂ 3) ∞ C]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance wallPatch6 : MeasurableSpace C := borel C
local instance wallPatch7 : BorelSpace C := ⟨rfl⟩
local instance wallPatch8 : MeasurableSpace N := borel N
local instance wallPatch9 : BorelSpace N := ⟨rfl⟩
local instance wallPatch10 : MeasurableSpace S := borel S
local instance wallPatch11 : BorelSpace S := ⟨rfl⟩

theorem wall_inducedMetric_eq (surface : EmbeddedSurface C S) (ambientSurface : EmbeddedSurface N S)
    (collarData : SmoothInitialData C) (ambientData : SmoothInitialData N)
    (embedding : C → N) (hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ embedding)
    (hmap : ambientSurface.map = embedding ∘ surface.map)
    (hmetric : ∀ point first second,
      collarData.metric.inner point first second = ambientData.metric.inner (embedding point)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) embedding point first)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) embedding point second))
    (point : S) (first second : SurfaceTangent point) :
    surface.inducedMetric collarData point first second =
      ambientSurface.inducedMetric ambientData point first second := by
  have hderivative : ambientSurface.differential point =
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) embedding (surface.map point)).comp
        (surface.differential point) := by
    change mfderiv (𝓡 2) (𝓡∂ 3) ambientSurface.map point = _
    rw [hmap]
    exact mfderiv_comp point (hsmooth.mdifferentiableAt (by simp))
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
  have hpointMap : ambientSurface.map point = embedding (surface.map point) := congrFun hmap point
  rw [surface.inducedMetric_apply, ambientSurface.inducedMetric_apply, hpointMap, hderivative]
  exact hmetric (surface.map point) (surface.differential point first) (surface.differential point second)

end
end JSPPenrose.EmbeddedSurface
