module

public import JSPPenrose.IntrinsicVolume
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
The asymptotically flat manifold has a countable cover by compact convex
coordinate regions. Each region is a closed Euclidean ball intersected
with the model half-space. It has unique differentiability and contains
a relative coordinate neighborhood of every point assigned to it.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

theorem uniqueDiffOn_closedBall_inter_halfSpace
    {center : SpatialPoint} (hcenter : center ∈ range (𝓡∂ 3))
    {radius : ℝ} (hradius : 0 < radius) :
    UniqueDiffOn ℝ (closedBall center radius ∩ range (𝓡∂ 3)) := by
  apply uniqueDiffOn_convex ((convex_closedBall center radius).inter (𝓡∂ 3).convex_range)
  obtain ⟨point, hball, hinterior⟩ := mem_closure_iff.mp
    ((𝓡∂ 3).range_subset_closure_interior hcenter)
    (ball center radius) isOpen_ball (mem_ball_self hradius)
  refine ⟨point, ?_⟩
  rw [interior_inter]
  exact ⟨mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall), hinterior⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem exists_compact_coordinate_radius (center : M) :
    ∃ radius > (0 : ℝ),
      closedBall (extChartAt (𝓡∂ 3) center center) radius ∩ range (𝓡∂ 3) ⊆
        (extChartAt (𝓡∂ 3) center).target := by
  exact (nhdsWithin_hasBasis Metric.nhds_basis_closedBall (range (𝓡∂ 3))).mem_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) center)

namespace AsymptoticEnd

theorem exists_countable_compact_convex_coordinate_cover (endChart : AsymptoticEnd M) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      ∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point) := by
  choose radius hradius htarget using fun center : M => exists_compact_coordinate_radius center
  let neighborhood (center : M) : Set M :=
    (extChartAt (𝓡∂ 3) center).source ∩
      (extChartAt (𝓡∂ 3) center) ⁻¹' ball (extChartAt (𝓡∂ 3) center center) (radius center)
  have hneighborhood (center : M) : neighborhood center ∈ 𝓝 center :=
    inter_mem (extChartAt_source_mem_nhds center)
      ((continuousAt_extChartAt center).preimage_mem_nhds
        (ball_mem_nhds _ (hradius center)))
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  obtain ⟨centers, hcountable, hcover⟩ := countable_cover_nhds_of_sigmaCompact hneighborhood
  let region (patch : centers) : Set SpatialPoint :=
    closedBall (extChartAt (𝓡∂ 3) patch.val patch.val) (radius patch.val) ∩ range (𝓡∂ 3)
  refine ⟨centers, hcountable, region, ?_, ?_, ?_, ?_, ?_⟩
  · intro patch
    exact (isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range
  · intro patch
    exact (convex_closedBall _ _).inter (𝓡∂ 3).convex_range
  · intro patch
    exact uniqueDiffOn_closedBall_inter_halfSpace
      (extChartAt_target_subset_range patch.val (mem_extChartAt_target patch.val)) (hradius patch.val)
  · intro patch
    exact htarget patch.val
  · intro point
    have hcovered : point ∈ ⋃ center ∈ centers, neighborhood center := by
      rw [hcover]
      exact mem_univ point
    obtain ⟨center, hcenter, hpoint⟩ := mem_iUnion₂.mp hcovered
    refine ⟨⟨center, hcenter⟩, hpoint.1, ?_⟩
    exact inter_mem
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hpoint.2)) self_mem_nhdsWithin

end AsymptoticEnd

end

end JSPPenrose
