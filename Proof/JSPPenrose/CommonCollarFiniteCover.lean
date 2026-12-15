import JSPPenrose.NormalCollarCompactCoordinates
import JSPPenrose.CollarFiniteAtlas

/-!
A compact collar has a finite family of genuine interior charts whose
compact tangential cores cover every smaller closed time strip.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  {left right : ℝ} [Fact (left < right)]

theorem exists_finite_common_collar_charts (past future : ℝ) (_hpast : 0 ≤ past)
    (_hfuture : 0 < future) (hleft : left < -past) (hright : future < right) :
    let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∃ centers : Finset S, centers.Nonempty ∧ ∃ radius : S → ℝ,
      (∀ center, 0 < radius center ∧ closedBall (chartAt SurfacePoint center center) (radius center) ⊆
        (chartAt SurfacePoint center).target) ∧
      (∀ center ∈ centers,
        (fun pair : ℝ × SurfacePoint => CollarCoordinates.leafInclusion pair.1 pair.2) ''
            (Icc (-past) future ×ˢ closedBall (chartAt SurfacePoint center center) (radius center)) ⊆
          (ProductCollar.interiorChart (left := left) (right := right) center).chart.target) ∧
      ∀ point : S × Icc left right, compactTime point ∈ Icc (-past) future →
        ∃ center ∈ centers,
          point ∈ (ProductCollar.interiorChart (left := left) (right := right) center).chart.source ∧
          BoundaryModel.projection ((ProductCollar.interiorChart center).chart point) ∈
            closedBall (chartAt SurfacePoint center center) (radius center) := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  have hchoice (center : S) : ∃ radius : ℝ, 0 < radius ∧
      closedBall (chartAt SurfacePoint center center) radius ⊆ (chartAt SurfacePoint center).target :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((chartAt SurfacePoint center).open_target.mem_nhds
        ((chartAt SurfacePoint center).map_source (mem_chart_source SurfacePoint center)))
  choose radius hradius htarget using hchoice
  let neighborhood (center : S) : Set S := (chartAt SurfacePoint center).source ∩
    (chartAt SurfacePoint center) ⁻¹' ball (chartAt SurfacePoint center center) (radius center)
  have hopen (center : S) : IsOpen (neighborhood center) :=
    (chartAt SurfacePoint center).continuousOn_toFun.isOpen_inter_preimage
      (chartAt SurfacePoint center).open_source isOpen_ball
  have hcover : (univ : Set S) ⊆ ⋃ center : S, neighborhood center := by
    intro point _
    exact mem_iUnion.mpr ⟨point, mem_chart_source SurfacePoint point, mem_preimage.mpr (mem_ball_self (hradius point))⟩
  obtain ⟨centers, hcenters⟩ := isCompact_univ.elim_finite_subcover neighborhood hopen hcover
  have hnonempty : centers.Nonempty := by
    obtain ⟨center, hcenter, _⟩ := mem_iUnion₂.mp (hcenters (mem_univ (Classical.arbitrary S)))
    exact ⟨center, hcenter⟩
  refine ⟨centers, hnonempty, radius, fun center => ⟨hradius center, htarget center⟩, ?_, ?_⟩
  · intro center hcenter coordinate hcoordinate
    obtain ⟨⟨currentTime, spatial⟩, hpair, rfl⟩ := hcoordinate
    rw [ProductCollar.interiorChart_target]
    have hprojection : BoundaryModel.projection (CollarCoordinates.leafInclusion currentTime spatial) = spatial := by
      ext index
      exact CollarCoordinates.leafInclusion_succ currentTime spatial index
    dsimp only
    rw [mem_ofPred, hprojection, CollarCoordinates.leafInclusion_zero]
    exact ⟨htarget center hpair.2, hleft.trans_le hpair.1.1, hpair.1.2.trans_lt hright⟩
  · intro point htime
    obtain ⟨center, hcenter, hpoint⟩ := mem_iUnion₂.mp (hcenters (mem_univ point.1))
    refine ⟨center, hcenter, ?_, ?_⟩
    · rw [ProductCollar.interiorChart_source]
      exact ⟨hpoint.1, hleft.trans_le htime.1, htime.2.trans_lt hright⟩
    · change BoundaryModel.projection
        (BoundaryModel.split (chartAt SurfacePoint center point.1, point.2.val)) ∈ _
      have hprojection : BoundaryModel.projection
          (BoundaryModel.split (chartAt SurfacePoint center point.1, point.2.val)) =
          chartAt SurfacePoint center point.1 := by
        change (BoundaryModel.split.symm
          (BoundaryModel.split (chartAt SurfacePoint center point.1, point.2.val))).1 = _
        rw [BoundaryModel.split.symm_apply_apply]
      rw [hprojection]
      exact ball_subset_closedBall hpoint.2

end

end JSPPenrose.NormalCollarData
