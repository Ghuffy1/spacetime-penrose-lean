module

public import JSPPenrose.ArtificialSphereNeighborhood
public import JSPPenrose.CoordinateTruncationGeometry
public import JSPPenrose.ReflectedTangentialCoefficient
public import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential

/-! Closed coordinate truncations have unique manifold differentials at both faces. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem uniqueMDiffOn_compl_outerTail (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius < radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ) :
    UniqueMDiffOn (𝓡∂ 3) (endChart.outerTail radius)ᶜ := by
  intro point hpoint
  rcases (endChart.mem_compl_outerTail_iff_interior_or_sphere hlarge.le hcore point).mp hpoint with
    hinterior | ⟨hsource, hsphere⟩
  · exact (isOpen_interior.uniqueMDiffWithinAt hinterior).mono interior_subset
  obtain ⟨chart, coordinateRadius, hcoordinateRadius, hchartSource, hzero, hball,
      hchartEnd, hside, hsphereChart⟩ :=
    ArtificialSphereCoordinates.exists_smooth_artificial_sphere_chart
      endChart radius hlarge (endChart.chart point) hsphere
  have hchartPoint : point ∈ chart.chart.source := by
    simpa only [endChart.chart.left_inv hsource] using hchartSource
  have hzeroPoint : chart.chart point = 0 := by
    simpa only [endChart.chart.left_inv hsource] using hzero
  have htarget : chart.chart point ∈ chart.chart.target := chart.chart.map_source hchartPoint
  have hhalf : chart.chart point ∈ closedUpperHalfSpace (0 : SpatialIndex) := by
    simp only [closedUpperHalfSpace, mem_setOf_eq, hzeroPoint, PiLp.zero_apply, le_refl]
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, SpatialPoint)
      (closedUpperHalfSpace (0 : SpatialIndex)) (chart.chart point) :=
    ((uniqueDiffOn_closedUpperHalfSpace 0) _ hhalf).uniqueMDiffWithinAt
  have himage := (hunique.inter (chart.chart.open_target.mem_nhds htarget)).image_denseRange
    (chart.chart_differentiable.symm.mdifferentiableAt htarget).hasMFDerivAt.hasMFDerivWithinAt
    (chart.chart_differentiable.symm.mfderiv_surjective htarget).denseRange
  have hsubset : chart.chart.symm ''
      (closedUpperHalfSpace (0 : SpatialIndex) ∩ chart.chart.target) ⊆
        (endChart.outerTail radius)ᶜ := by
    rintro other ⟨coordinate, ⟨hcoordinate, hcoordinateTarget⟩, rfl⟩
    rw [← endChart.closure_interior_compl_outerTail hlarge.le hcore]
    apply (ManifoldMixedGraph.ArtificialDirichlet.sphere_chart_closure_iff chart
      (interior (endChart.outerTail radius)ᶜ) hside
      (chart.chart.map_target hcoordinateTarget)).mpr
    simpa only [chart.chart.right_inv hcoordinateTarget, closedUpperHalfSpace, Set.mem_setOf_eq] using hcoordinate
  simpa only [chart.chart.left_inv hchartPoint] using himage.mono hsubset

end

end JSPPenrose.AsymptoticEnd
