module

public import JSPPenrose.ReflectedRegionChart
public import JSPPenrose.CoordinateNormalFlux
public import JSPPenrose.SurfaceOutwardNormal

/-!
The canonical outward normal equals the unit gradient of an outward
coordinate, and the negative unit gradient of an inward coordinate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_neg (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    data.gradient (-function) point = -data.gradient function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_neg, map_neg]

theorem tangentNorm_neg (data : SmoothInitialData M) (point : M) (vector : SpatialTangent point) :
    data.tangentNorm point (-vector) = data.tangentNorm point vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm, norm_neg]

theorem unitGradient_neg (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    data.unitGradient (-function) point = -data.unitGradient function point := by
  rw [unitGradient, unitGradient, data.gradient_neg, data.tangentNorm_neg, smul_neg]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem outwardUnitNormal_eq_coordinate_unitGradient
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (region : Set M)
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (chart : SmoothCoordinateChart M)
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ chart.chart point 0 ≤ 0)
    (point : S) (hpoint : surface.map point ∈ chart.chart.source) :
    (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point =
      data.unitGradient chart.normalCoordinate (surface.map point) := by
  have hsurface : ∀ other ∈ chart.chart.source,
      other ∈ range surface.map ↔ chart.chart other 0 = 0 := by
    intro other hother
    rw [← hfrontier]
    exact ((chart.isImage_zero_of_region_side hside) hother).symm
  apply surface.outwardUnitNormal_value_eq data region hregular hfrontier hinterior point
  filter_upwards [chart.chart.open_source.mem_nhds hpoint] with other hother
  exact ⟨chart.normalCoordinate_smoothAt hother, chart.normalCoordinate_regular hother,
    hside other hother, hsurface other hother⟩

theorem outwardUnitNormal_eq_neg_coordinate_unitGradient
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (region : Set M)
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (chart : SmoothCoordinateChart M)
    (hside : ∀ point ∈ chart.chart.source, point ∈ region ↔ 0 ≤ chart.chart point 0)
    (point : S) (hpoint : surface.map point ∈ chart.chart.source) :
    (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point =
      -data.unitGradient chart.normalCoordinate (surface.map point) := by
  have hsurface : ∀ other ∈ chart.chart.source,
      other ∈ range surface.map ↔ chart.chart other 0 = 0 := by
    intro other hother
    rw [← hfrontier]
    exact ((chart.isImage_zero_of_nonnegative_region_side hside) hother).symm
  have hfunction : ∀ᶠ other in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (-chart.normalCoordinate) other ∧
      mvfderiv (I := 𝓡∂ 3) (-chart.normalCoordinate) other ≠ 0 ∧
      (other ∈ region ↔ (-chart.normalCoordinate) other ≤ 0) ∧
      (other ∈ range surface.map ↔ (-chart.normalCoordinate) other = 0) := by
    filter_upwards [chart.chart.open_source.mem_nhds hpoint] with other hother
    refine ⟨(chart.normalCoordinate_smoothAt hother).neg, ?_, ?_, ?_⟩
    · rw [mvfderiv_neg]
      exact neg_ne_zero.mpr (chart.normalCoordinate_regular hother)
    · simpa only [Pi.neg_apply, SmoothCoordinateChart.normalCoordinate, neg_nonpos] using hside other hother
    · simpa only [Pi.neg_apply, SmoothCoordinateChart.normalCoordinate, neg_eq_zero] using hsurface other hother
  have hnormal := surface.outwardUnitNormal_value_eq data region hregular hfrontier hinterior point hfunction
  rw [data.unitGradient_neg] at hnormal
  exact hnormal

theorem exists_inward_smoothCoordinateChart_with_normal
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (region : Set M)
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S) :
    ∃ chart : SmoothCoordinateChart M,
      surface.map point ∈ chart.chart.source ∧
      chart.chart (surface.map point) 0 = 0 ∧
      (∀ x ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint x) ∧
      (∀ x ∈ chart.chart.source, x ∈ region ↔ 0 ≤ chart.chart x 0) ∧
      chart.chart.IsImage (interior region) {coordinate : SpatialPoint | 0 < coordinate 0} ∧
      chart.chart.IsImage (frontier region) {coordinate : SpatialPoint | coordinate 0 = 0} ∧
      (∀ other : S, surface.map other ∈ chart.chart.source →
        (surface.outwardUnitNormal data region hregular hfrontier hinterior).value other =
          -data.unitGradient chart.normalCoordinate (surface.map other)) := by
  obtain ⟨chart, hsource, hzero, hsourceInterior, hside, hinside, hboundary⟩ :=
    surface.exists_inward_smoothCoordinateChart hregular hfrontier.le point
      (by rw [hfrontier]; exact mem_range_self point) (hinterior point)
  exact ⟨chart, hsource, hzero, hsourceInterior, hside, hinside, hboundary,
    fun other hother => surface.outwardUnitNormal_eq_neg_coordinate_unitGradient
      data region hregular hfrontier hinterior chart hside other hother⟩

end

end JSPPenrose.EmbeddedSurface
