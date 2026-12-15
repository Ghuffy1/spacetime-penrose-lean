module

public import JSPPenrose.HypersurfaceTrace
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
Smooth embedded two-dimensional surfaces in the original initial-data manifold.
The induced metric and tensor are pullbacks along the actual differential.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

abbrev SurfacePoint := EuclideanSpace ℝ (Fin 2)

abbrev SurfaceTangent {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    (point : S) := TangentSpace (𝓡 2) point

structure EmbeddedSurface (M S : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] where
  map : S → M
  smoothEmbedding : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ map

namespace EmbeddedSurface

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def differential (surface : EmbeddedSurface M S) (point : S) :
    SurfaceTangent point →L[ℝ] SpatialTangent (surface.map point) :=
  mfderiv (𝓡 2) (𝓡∂ 3) surface.map point

theorem differential_injective (surface : EmbeddedSurface M S) (point : S) :
    Function.Injective (surface.differential point) :=
  surface.smoothEmbedding.isImmersion.mfderiv_injective (by simp) point

def tangentPlane (surface : EmbeddedSurface M S) (point : S) :
    Submodule ℝ (SpatialTangent (surface.map point)) :=
  LinearMap.range (surface.differential point).toLinearMap

theorem tangentPlane_finrank (surface : EmbeddedSurface M S) (point : S) :
    Module.finrank ℝ (surface.tangentPlane point) = 2 := by
  unfold tangentPlane
  rw [LinearMap.finrank_range_of_inj (surface.differential_injective point)]
  change Module.finrank ℝ SurfacePoint = 2
  simp [SurfacePoint]

theorem compact_range (surface : EmbeddedSurface M S) [CompactSpace S] :
    IsCompact (Set.range surface.map) :=
  isCompact_range surface.smoothEmbedding.contMDiff.continuous

theorem closed_range (surface : EmbeddedSurface M S) [CompactSpace S] [T2Space M] :
    IsClosed (Set.range surface.map) := surface.compact_range.isClosed

def inducedMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (point : S) :
    SurfaceTangent point →L[ℝ] SurfaceTangent point →L[ℝ] ℝ :=
  (data.metric.inner (surface.map point)).bilinearComp
    (surface.differential point) (surface.differential point)

def inducedTensor (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (point : S) :
    SurfaceTangent point →L[ℝ] SurfaceTangent point →L[ℝ] ℝ :=
  (data.secondFundamentalForm (surface.map point)).bilinearComp
    (surface.differential point) (surface.differential point)

theorem inducedMetric_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (v w : SurfaceTangent point) :
    surface.inducedMetric data point v w = data.metric.inner (surface.map point)
      (surface.differential point v) (surface.differential point w) := rfl

theorem inducedTensor_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (v w : SurfaceTangent point) :
    surface.inducedTensor data point v w = data.secondFundamentalForm (surface.map point)
      (surface.differential point v) (surface.differential point w) := rfl

theorem inducedMetric_symmetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (v w : SurfaceTangent point) :
    surface.inducedMetric data point v w = surface.inducedMetric data point w v :=
  data.metric.symm _ _ _

theorem inducedTensor_symmetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (v w : SurfaceTangent point) :
    surface.inducedTensor data point v w = surface.inducedTensor data point w v :=
  data.tensor_symmetric _ _ _

theorem inducedMetric_pos (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (v : SurfaceTangent point) (hv : v ≠ 0) :
    0 < surface.inducedMetric data point v v := by
  apply data.metric.pos
  intro hzero
  apply hv
  exact surface.differential_injective point (by simpa using hzero)

def IsUnitNormalAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (normal : SpatialTangent (surface.map point)) : Prop :=
  data.metric.inner (surface.map point) normal normal = 1 ∧
    ∀ v : SurfaceTangent point,
      data.metric.inner (surface.map point) normal (surface.differential point v) = 0

theorem unitNormal_neg (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    surface.IsUnitNormalAt data point (-normal) := by
  constructor
  · simpa only [map_neg, neg_apply, neg_neg] using hnormal.1
  · intro v
    simpa only [map_neg, neg_apply, neg_zero] using congrArg Neg.neg (hnormal.2 v)

theorem tangentPlane_eq_normalKernel (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    surface.tangentPlane point =
      LinearMap.ker (data.metric.inner (surface.map point) normal).toLinearMap := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hunit : inner ℝ normal normal = 1 := hnormal.1
  have hdimension := MetricContraction.normalProjection_finrank hunit
  rw [MetricContraction.normalProjection_range hunit] at hdimension
  have hform : innerSL ℝ normal = data.metric.inner (surface.map point) normal := by
    ext vector
    rfl
  have hspace : Module.finrank ℝ (SpatialTangent (surface.map point)) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  rw [hform, hspace] at hdimension
  have hkernel : Module.finrank ℝ
      (LinearMap.ker (data.metric.inner (surface.map point) normal).toLinearMap) = 2 := by
    omega
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro vector ⟨other, rfl⟩
    exact hnormal.2 other
  · rw [surface.tangentPlane_finrank, hkernel]

theorem tangentPlane_eq_projection_range (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    surface.tangentPlane point =
      LinearMap.range (MetricContraction.normalProjection normal).toLinearMap := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [MetricContraction.normalProjection_range hnormal.1]
  exact surface.tangentPlane_eq_normalKernel data point hnormal

def tangentialTrace (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (normal : SpatialTangent (surface.map point)) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.tangentialTensorTrace (data.secondFundamentalForm (surface.map point)) normal

theorem tangentialTrace_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (normal : SpatialTangent (surface.map point)) :
    surface.tangentialTrace data point normal =
      data.intrinsicTrace data.secondFundamentalForm (surface.map point) -
        data.secondFundamentalForm (surface.map point) normal normal := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact MetricContraction.tangentialTensorTrace_eq _ _

theorem tangentialTrace_timeReverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (normal : SpatialTangent (surface.map point)) :
    surface.tangentialTrace data.timeReverse point normal = -surface.tangentialTrace data point normal := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change MetricContraction.tangentialTensorTrace (-(data.secondFundamentalForm (surface.map point))) normal = _
  exact MetricContraction.tangentialTensorTrace_neg _ _

end EmbeddedSurface

end

end JSPPenrose
