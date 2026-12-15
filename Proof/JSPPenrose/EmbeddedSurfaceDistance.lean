module

public import JSPPenrose.EmbeddedSurfaceNormalized

/-!
The induced surface length distance and the ambient restricted distance
have arbitrarily small local multiplicative discrepancy.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology Bundle NNReal

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [T2Space S]

theorem exists_local_distance_comparison (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) {factor : ℝ≥0} (hfactor : 1 < factor) :
    letI : EMetricSpace M := data.metricEMetricSpace
    letI : EMetricSpace S := surface.inducedEMetricSpace data
    ∃ neighborhood ∈ 𝓝 center, ∀ first ∈ neighborhood, ∀ second ∈ neighborhood,
      edist first second ≤ (factor : ℝ≥0∞) ^ 3 * edist (surface.map first) (surface.map second) := by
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
  obtain ⟨surfaceNeighborhood, hsurfaceNeighborhood, hsurfaceSource, -, hsurfaceInverse⟩ :=
    RiemannianVolume.normalizedChart_bilipschitz_nhds (I := 𝓡 2) center
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := center)) hfactor
  obtain ⟨ambientNeighborhood, hambientNeighborhood, -, hambientForward⟩ :=
    RiemannianVolume.normalizedChart_lipschitzOn_nhds (I := 𝓡∂ 3)
      (surface.map center) hfactor
  obtain ⟨coordinateNeighborhood, hcoordinateNeighborhood, hcoordinateComparison⟩ :=
    surface.normalizedEmbedding_near_isometry data center hfactor
  have hsurfacePreimage :
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center) ⁻¹'
        coordinateNeighborhood ∈ 𝓝 center :=
    (RiemannianVolume.normalizedChart_smoothAt (I := 𝓡 2) center
      (mem_extChartAt_source center)).continuousAt.preimage_mem_nhds hcoordinateNeighborhood
  have hambientPreimage : surface.map ⁻¹' ambientNeighborhood ∈ 𝓝 center :=
    surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
      hambientNeighborhood
  let neighborhood := surfaceNeighborhood ∩ surface.map ⁻¹' ambientNeighborhood ∩
    (RiemannianVolume.normalizedChart (I := 𝓡 2) center) ⁻¹' coordinateNeighborhood
  have hneighborhood : neighborhood ∈ 𝓝 center :=
    inter_mem (inter_mem hsurfaceNeighborhood hambientPreimage) hsurfacePreimage
  refine ⟨neighborhood, hneighborhood, ?_⟩
  intro first hfirst second hsecond
  have hsourceFirst := hsurfaceSource hfirst.1.1
  have hsourceSecond := hsurfaceSource hsecond.1.1
  have hnormalizedFirst : surface.normalizedEmbedding center
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center first) =
      RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center) (surface.map first) := by
    unfold normalizedEmbedding
    rw [RiemannianVolume.normalizedInverse_chart center hsourceFirst]
  have hnormalizedSecond : surface.normalizedEmbedding center
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center second) =
      RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center) (surface.map second) := by
    unfold normalizedEmbedding
    rw [RiemannianVolume.normalizedInverse_chart center hsourceSecond]
  have hinverse := hsurfaceInverse
    (show RiemannianVolume.normalizedChart (I := 𝓡 2) center first ∈
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center) '' surfaceNeighborhood from
        ⟨first, hfirst.1.1, rfl⟩)
    (show RiemannianVolume.normalizedChart (I := 𝓡 2) center second ∈
      (RiemannianVolume.normalizedChart (I := 𝓡 2) center) '' surfaceNeighborhood from
        ⟨second, hsecond.1.1, rfl⟩)
  rw [RiemannianVolume.normalizedInverse_chart center hsourceFirst,
    RiemannianVolume.normalizedInverse_chart center hsourceSecond] at hinverse
  have hcomparison := (hcoordinateComparison
    (RiemannianVolume.normalizedChart (I := 𝓡 2) center first) hfirst.2
    (RiemannianVolume.normalizedChart (I := 𝓡 2) center second) hsecond.2).2
  rw [hnormalizedFirst, hnormalizedSecond] at hcomparison
  have hcomparisonENorm :
      edist (RiemannianVolume.normalizedChart (I := 𝓡 2) center first)
          (RiemannianVolume.normalizedChart (I := 𝓡 2) center second) ≤
        (factor : ℝ≥0∞) *
          edist (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
              (surface.map first))
            (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
              (surface.map second)) := by
    rw [← dist_eq_norm, ← dist_eq_norm] at hcomparison
    let ambientDistance : ℝ :=
      dist (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
          (surface.map first))
        (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
          (surface.map second))
    have hreal : ENNReal.ofReal
        (dist (RiemannianVolume.normalizedChart (I := 𝓡 2) center first)
          (RiemannianVolume.normalizedChart (I := 𝓡 2) center second)) ≤
        ENNReal.ofReal ((factor : ℝ) * ambientDistance) :=
      ENNReal.ofReal_le_ofReal hcomparison
    have hproduct : ENNReal.ofReal ((factor : ℝ) * ambientDistance) =
        (factor : ℝ≥0∞) * ENNReal.ofReal ambientDistance := by
      calc
        _ = ENNReal.ofReal (factor : ℝ) * ENNReal.ofReal ambientDistance :=
          ENNReal.ofReal_mul (p := (factor : ℝ)) (q := ambientDistance) factor.property
        _ = _ := congrArg (fun coefficient : ℝ≥0∞ =>
          coefficient * ENNReal.ofReal ambientDistance)
          (ENNReal.ofReal_coe_nnreal (p := factor))
    rw [hproduct] at hreal
    simpa only [edist_dist, ambientDistance] using hreal
  calc
    edist first second ≤ (factor : ℝ≥0∞) *
        edist (RiemannianVolume.normalizedChart (I := 𝓡 2) center first)
          (RiemannianVolume.normalizedChart (I := 𝓡 2) center second) := hinverse
    _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) *
        edist (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
            (surface.map first))
          (RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (surface.map center)
            (surface.map second))) := by
              exact mul_le_mul_right hcomparisonENorm _
    _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) * ((factor : ℝ≥0∞) *
        edist (surface.map first) (surface.map second))) := by
          gcongr
          exact hambientForward hfirst.1.2 hsecond.1.2
    _ = _ := by ring

end

end JSPPenrose.EmbeddedSurface
