module

public import JSPPenrose.EmbeddedSurfaceMetric
public import JSPPenrose.RiemannianMapLipschitz
public import JSPPenrose.SurfaceArea

/-!
Lengths of paths in the induced surface metric agree with their ambient
lengths. The surface inclusion decreases the associated length distances.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Bundle NNReal

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

/-- The inclusion differential preserves the norms supplied by the induced metric. -/
theorem differential_norm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (vector : SurfaceTangent point) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ‖surface.differential point vector‖ = ‖vector‖ := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

theorem differential_eNorm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) (vector : SurfaceTangent point) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ‖surface.differential point vector‖ₑ = ‖vector‖ₑ := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  exact eNorm_eq_iff_norm_eq.mpr (surface.differential_norm data point vector)

/-- Every smooth surface path has exactly the same length in the ambient manifold. -/
theorem pathELength_map (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {path : ℝ → S} (hpath : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 path) (first last : ℝ) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    pathELength (𝓡∂ 3) (surface.map ∘ path) first last =
      pathELength (𝓡 2) path first last := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro parameter _
  change ‖mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (surface.map ∘ path) parameter 1‖ₑ =
    ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 2) path parameter 1‖ₑ
  rw [mfderiv_comp parameter
    (surface.smoothEmbedding.contMDiff.mdifferentiable (by simp) _)
    (hpath.mdifferentiable (by simp) _)]
  change ‖surface.differential (path parameter)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) path parameter 1)‖ₑ = _
  exact surface.differential_eNorm data _ _

section Distance

variable [T2Space M] [T2Space S]

local instance : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)

/-- The surface distance is constructed from lengths for the actual induced metric. -/
@[reducible] def inducedEMetricSpace (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) : EMetricSpace S :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SurfacePoint (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, (surface.inducedMetric_contMDiff data).continuous,
      fun _ _ _ => rfl⟩
  EMetricSpace.ofRiemannianMetric (𝓡 2) S

/-- Allowing ambient paths can only decrease the distance between two surface points. -/
theorem lipschitzWith_map (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    letI : EMetricSpace M := data.metricEMetricSpace
    letI : EMetricSpace S := surface.inducedEMetricSpace data
    LipschitzWith 1 surface.map := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SurfacePoint (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, (surface.inducedMetric_contMDiff data).continuous,
      fun _ _ _ => rfl⟩
  letI : EMetricSpace M := data.metricEMetricSpace
  letI : EMetricSpace S := surface.inducedEMetricSpace data
  letI : IsRiemannianManifold (𝓡∂ 3) M := ⟨fun _ _ => rfl⟩
  letI : IsRiemannianManifold (𝓡 2) S := ⟨fun _ _ => rfl⟩
  apply RiemannianVolume.lipschitzWith_of_differential_bound
    (surface.smoothEmbedding.contMDiff.of_le (by simp)) (by norm_num)
  intro point
  apply ContinuousLinearMap.opENorm_le_bound
  intro vector
  change ‖surface.differential point vector‖ₑ ≤ (1 : ℝ≥0∞) * ‖vector‖ₑ
  rw [surface.differential_eNorm data point vector, one_mul]

local instance : MeasurableSpace S := borel S

/-- Normalized intrinsic area for the actual induced length distance. -/
def inducedAreaMeasure (surface : EmbeddedSurface M S) (data : SmoothInitialData M) : Measure S :=
  letI : EMetricSpace S := surface.inducedEMetricSpace data
  letI : MeasurableSpace S := borel _
  letI : BorelSpace S := ⟨rfl⟩
  GeometricMeasure.ofDimension 2 S

/-- Ambient surface area is bounded by intrinsic induced area on every set. -/
theorem surfaceAreaMeasure_image_le_induced (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (region : Set S) :
    data.surfaceAreaMeasure (surface.map '' region) ≤ surface.inducedAreaMeasure data region := by
  letI : EMetricSpace M := data.metricEMetricSpace
  letI : EMetricSpace S := surface.inducedEMetricSpace data
  letI : MeasurableSpace M := borel _
  letI : BorelSpace M := ⟨rfl⟩
  letI : MeasurableSpace S := borel _
  letI : BorelSpace S := ⟨rfl⟩
  have h := GeometricMeasure.lipschitzOn_image_le 2
    ((surface.lipschitzWith_map data).lipschitzOnWith (s := region))
  change GeometricMeasure.ofDimension 2 M (surface.map '' region) ≤
    GeometricMeasure.ofDimension 2 S region
  simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using h

theorem area_le_induced (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    surface.area data ≤ surface.inducedAreaMeasure data Set.univ := by
  simpa only [area, Set.image_univ] using surface.surfaceAreaMeasure_image_le_induced data Set.univ

end Distance

end

end JSPPenrose.EmbeddedSurface
