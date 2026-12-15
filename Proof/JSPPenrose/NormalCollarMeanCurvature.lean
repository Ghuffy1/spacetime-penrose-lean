import JSPPenrose.NormalCollarMetricRow

/-!
Mean curvature of the original unit normal in the actual normal collar
chart. The coordinate normal and the normalized seam metric row are
derived from the collar's prescribed initial velocity.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarChart

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

omit [T2Space M] in
theorem meanCurvature
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (hsource : ∀ point, ((0 : ℝ), point) ∈ collar.source)
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source) :
    let localChart := chart collar hforward hinverse center
    let coordinate := CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)
    normal.meanCurvature point = CollarCoordinates.gaussianNormalTrace
      (fun first second => localChart.metricInCoordinates data coordinate first.succ second.succ)
      (fun first second => partialDerivative 0
        (fun other => localChart.metricInCoordinates data other first.succ second.succ) coordinate) / 2 := by
  let localChart := chart collar hforward hinverse center
  let coordinate := CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point)
  obtain ⟨hchartSource, hchartValue⟩ :=
    chart_at_zero collar hforward hinverse center point hpoint (hsource point)
  rw [hzero] at hchartSource hchartValue
  change localChart.chart (surface.map point) = coordinate at hchartValue
  have htarget : coordinate ∈ localChart.chart.target := by
    rw [← hchartValue]
    exact localChart.chart.map_source hchartSource
  have hinverseValue : surface.map point = localChart.chart.symm coordinate := by
    rw [← hchartValue, localChart.chart.left_inv hchartSource]
  have hnormal : ∀ᶠ other in 𝓝 point,
      localChart.coordinateVector 0 (surface.map other) = normal.value other := by
    filter_upwards [(chartAt SurfacePoint center).open_source.mem_nhds hpoint] with other hother
    exact coordinateVector_zero normal collar hforward hinverse hzero hvelocity
      center other hother (hsource other)
  exact normal.meanCurvature_normalized_seam point localChart
    (chartAt SurfacePoint center point) htarget hinverseValue
    (metric_normal_row_germ normal collar hforward hinverse hzero hvelocity center point hpoint hsource)
    hnormal

end

end JSPPenrose.NormalCollarChart
