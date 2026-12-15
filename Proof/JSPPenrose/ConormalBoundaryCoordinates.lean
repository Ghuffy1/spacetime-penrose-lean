module

public import JSPPenrose.AnalyticPatchCoordinates

/-!
Boundary coordinates for an arbitrary smooth positive definite principal
matrix. The existing manifold boundary chart is composed with its actual
normal-coordinate-preserving shear.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose

open Filter Manifold Matrix MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

structure ConormalBoundaryPatch (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  center : BoundaryPoint M
  coefficient : SpatialPoint → SpatialPoint
  coefficient_normal : ∀ point, coefficient point 0 = 0
  change : OpenPartialHomeomorph SpatialPoint SpatialPoint
  formula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient
  forward_smooth : ContDiffOn ℝ ∞ change change.source
  inverse_smooth : ContDiffOn ℝ ∞ change.symm change.target
  coefficient_smooth : ContDiffOn ℝ ∞ coefficient change.source
  maps_halfSpace : MapsTo change (change.source ∩ range (𝓡∂ 3))
    (extChartAt (𝓡∂ 3) center.val).target
  outerRadius : ℝ
  outerRadius_pos : 0 < outerRadius
  closedBall_subset_source : closedBall (extChartAt (𝓡∂ 3) center.val center.val) outerRadius ⊆ change.source

namespace ConormalBoundaryPatch

def base (patch : ConormalBoundaryPatch M) : SpatialPoint :=
  extChartAt (𝓡∂ 3) patch.center.val patch.center.val

def radius (patch : ConormalBoundaryPatch M) : ℝ := patch.outerRadius / 8

theorem radius_pos (patch : ConormalBoundaryPatch M) : 0 < patch.radius :=
  div_pos patch.outerRadius_pos (by norm_num)

theorem radius_le_outerRadius (patch : ConormalBoundaryPatch M) : patch.radius ≤ patch.outerRadius := by
  dsimp only [radius]
  nlinarith [patch.outerRadius_pos]

theorem base_normal (patch : ConormalBoundaryPatch M) : patch.base 0 = 0 :=
  BoundaryPoint.height_on_boundary patch.center patch.center
    (_root_.mem_chart_source (EuclideanHalfSpace 3) patch.center.val)

theorem base_mem_source (patch : ConormalBoundaryPatch M) : patch.base ∈ patch.change.source :=
  patch.closedBall_subset_source (mem_closedBall_self patch.outerRadius_pos.le)

theorem change_normal (patch : ConormalBoundaryPatch M) (point : SpatialPoint) :
    patch.change point 0 = point 0 := by
  rw [patch.formula]
  exact BoundaryShear.shearMap_normal 0 patch.coefficient patch.coefficient_normal point

theorem change_base (patch : ConormalBoundaryPatch M) : patch.change patch.base = patch.base := by
  rw [patch.formula]
  exact BoundaryShear.shearMap_fix_interface 0 patch.coefficient patch.base patch.base_normal

theorem base_mem_target (patch : ConormalBoundaryPatch M) : patch.base ∈ patch.change.target := by
  simpa only [patch.change_base] using patch.change.map_source patch.base_mem_source

theorem inverse_base (patch : ConormalBoundaryPatch M) : patch.change.symm patch.base = patch.base := by
  simpa only [patch.change_base] using patch.change.left_inv patch.base_mem_source

theorem inverse_normal (patch : ConormalBoundaryPatch M) {point : SpatialPoint}
    (hpoint : point ∈ patch.change.target) : patch.change.symm point 0 = point 0 := by
  have h := patch.change_normal (patch.change.symm point)
  rw [patch.change.right_inv hpoint] at h
  exact h.symm

def coordinates (patch : ConormalBoundaryPatch M) : ScalarAnalyticCoordinates M where
  center := patch.center.val
  domain := (extChartAt (𝓡∂ 3) patch.center.val).source ∩
    (extChartAt (𝓡∂ 3) patch.center.val) ⁻¹'
      (patch.change.target ∩ patch.change.symm ⁻¹' ball patch.base patch.radius)
  target := closedBall patch.base patch.radius ∩ range (𝓡∂ 3)
  coordinate := patch.change.symm ∘ extChartAt (𝓡∂ 3) patch.center.val
  parametrization := (extChartAt (𝓡∂ 3) patch.center.val).symm ∘ patch.change
  modelDomain := range (𝓡∂ 3)
  target_subset_model := inter_subset_right
  target_nhdsWithin_center := by
    change closedBall patch.base patch.radius ∩ range (𝓡∂ 3) ∈
      𝓝[range (𝓡∂ 3)] (patch.change.symm patch.base)
    rw [patch.inverse_base]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ patch.radius_pos))
      self_mem_nhdsWithin
  domain_open := by
    apply (continuousOn_extChartAt patch.center.val).isOpen_inter_preimage
    · simpa only [extChartAt_source] using (chartAt (EuclideanHalfSpace 3) patch.center.val).open_source
    · exact patch.change.symm.isOpen_inter_preimage isOpen_ball
  center_mem_domain := by
    refine ⟨mem_extChartAt_source patch.center.val, patch.base_mem_target, ?_⟩
    change patch.change.symm patch.base ∈ ball patch.base patch.radius
    rw [patch.inverse_base]
    exact mem_ball_self patch.radius_pos
  coordinate_smooth := by
    apply patch.inverse_smooth.contMDiffOn.comp
      ((contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := patch.center.val) (n := ∞)).mono ?_) ?_
    · intro point hpoint
      simpa only [extChartAt_source] using hpoint.1
    · exact fun _ hpoint => hpoint.2.1
  parametrization_smooth := by
    have hforward : ContMDiffOn 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) ∞ patch.change
        (closedBall patch.base patch.radius ∩ range (𝓡∂ 3)) :=
      patch.forward_smooth.contMDiffOn.mono (fun _ hpoint => patch.closedBall_subset_source
        (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1))
    exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) patch.center.val).comp
      hforward (fun _ hpoint => patch.maps_halfSpace
        ⟨patch.closedBall_subset_source
          (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1), hpoint.2⟩)
  coordinate_mapsTo := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.2.2, ?_⟩
    have hrange := extChartAt_target_subset_range patch.center.val
      ((extChartAt (𝓡∂ 3) patch.center.val).map_source hpoint.1)
    rw [range_modelWithCornersEuclideanHalfSpace] at hrange ⊢
    change 0 ≤ patch.change.symm (extChartAt (𝓡∂ 3) patch.center.val point) 0
    rw [patch.inverse_normal hpoint.2.1]
    exact hrange
  parametrization_coordinate := by
    intro point hpoint
    change (extChartAt (𝓡∂ 3) patch.center.val).symm
      (patch.change (patch.change.symm (extChartAt (𝓡∂ 3) patch.center.val point))) = point
    rw [patch.change.right_inv hpoint.2.1, (extChartAt (𝓡∂ 3) patch.center.val).left_inv hpoint.1]
  coordinate_parametrization := by
    intro point hpoint
    have hsource := patch.closedBall_subset_source
      (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1)
    have htarget := patch.maps_halfSpace ⟨hsource, hpoint.2⟩
    change patch.change.symm ((extChartAt (𝓡∂ 3) patch.center.val)
      ((extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point))) = point
    rw [(extChartAt (𝓡∂ 3) patch.center.val).right_inv htarget, patch.change.left_inv hsource]

theorem exists_of_principal (center : BoundaryPoint M) (principal : TensorField)
    (hsmooth : ∀ row column, ContDiffOn ℝ ∞ (fun point => principal point row column)
      (extChartAt (𝓡∂ 3) center.val).target)
    (hpositive : ∀ point ∈ (extChartAt (𝓡∂ 3) center.val).target, (principal point).PosDef) :
    ∃ patch : ConormalBoundaryPatch M, patch.center = center ∧
      patch.coefficient = BoundaryShear.boundaryCoefficient 0 principal ∧
      ∀ point ∈ closedBall patch.base patch.outerRadius, point 0 = 0 →
        (∀ row, row ≠ 0 → BoundaryShear.transformedInverse 0
          (fun index => patch.coefficient point index) (principal point) row 0 = 0) ∧
        (∀ column, column ≠ 0 → BoundaryShear.transformedInverse 0
          (fun index => patch.coefficient point index) (principal point) 0 column = 0) := by
  let base := extChartAt (𝓡∂ 3) center.val center.val
  let coefficient := BoundaryShear.boundaryCoefficient 0 principal
  have hbase : base ∈ (extChartAt (𝓡∂ 3) center.val).target :=
    (extChartAt (𝓡∂ 3) center.val).map_source (mem_extChartAt_source center.val)
  have hbaseNormal : base 0 = 0 := BoundaryPoint.height_on_boundary center center
    (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  obtain ⟨original, hsource, htarget, hsubset, hformula, hforward, hinverse, hnormal,
    hinverseNormal, _hmixed⟩ := BoundaryShear.exists_smooth_orthogonalizing_chart 0
      (fun point hpoint => by simpa only [range_modelWithCornersEuclideanHalfSpace] using
        extChartAt_target_mem_nhdsWithin_of_mem hpoint) hsmooth hpositive hbase hbaseNormal
  have hfixed : original base = base := by
    rw [hformula]
    exact BoundaryShear.shearMap_fix_interface 0 coefficient base hbaseNormal
  have htargetNeighborhood : (extChartAt (𝓡∂ 3) center.val).target ∪ (range (𝓡∂ 3))ᶜ ∈ 𝓝 base :=
    extChartAt_target_union_compl_range_mem_nhds_of_mem hbase
  have hpreimage : original ⁻¹' ((extChartAt (𝓡∂ 3) center.val).target ∪ (range (𝓡∂ 3))ᶜ) ∈ 𝓝 base := by
    apply ((original.continuousOn base hsource).continuousAt (original.open_source.mem_nhds hsource))
    rwa [hfixed]
  obtain ⟨neighborhood, hneighborhood, hopen, hcenter⟩ :=
    _root_.mem_nhds_iff.mp (inter_mem (original.open_source.mem_nhds hsource) hpreimage)
  let change := original.restrOpen neighborhood hopen
  have hchangeSource : base ∈ change.source := ⟨hsource, hcenter⟩
  have hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target := by
    intro point hpoint
    rcases (hneighborhood hpoint.1.2).2 with htargetPoint | hnegative
    · exact htargetPoint
    · exfalso
      apply hnegative
      rw [range_modelWithCornersEuclideanHalfSpace] at hpoint ⊢
      change 0 ≤ original point 0
      rw [hnormal point hpoint.1.1]
      exact hpoint.2
  have hcoefficient : ContDiffOn ℝ ∞ coefficient change.source := by
    intro point hpoint
    have hsmoothAt := BoundaryShear.boundaryCoefficient_contDiffAt_of_projection 0
      (by simpa only [range_modelWithCornersEuclideanHalfSpace] using
        extChartAt_target_mem_nhdsWithin_of_mem (hsubset hpoint.1))
      (fun row column => hsmooth row column _ (hsubset hpoint.1))
      (hpositive _ (hsubset hpoint.1)).diag_pos
    exact hsmoothAt.contDiffWithinAt
  obtain ⟨radius, hradius, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (change.open_source.mem_nhds hchangeSource)
  let patch : ConormalBoundaryPatch M := {
    center := center
    coefficient := coefficient
    coefficient_normal := BoundaryShear.boundaryCoefficient_normal 0 principal
    change := change
    formula := hformula
    forward_smooth := hforward.mono inter_subset_left
    inverse_smooth := hinverse.mono (fun _ hp => hp.1)
    coefficient_smooth := hcoefficient
    maps_halfSpace := hmaps
    outerRadius := radius
    outerRadius_pos := hradius
    closedBall_subset_source := hball }
  refine ⟨patch, rfl, rfl, ?_⟩
  intro point hpoint hzero
  have hmember : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    have hprojected := hsubset (hball hpoint).1
    change NeumannReflection.normalProjection 0 point ∈
      (extChartAt (𝓡∂ 3) center.val).target at hprojected
    simpa only [BoundaryShear.normalProjection_fix 0 hzero] using hprojected
  have hsame : (fun index => patch.coefficient point index) =
      BoundaryShear.orthogonalizingCoefficient 0 (principal point) := by
    funext index
    simp only [patch, coefficient, BoundaryShear.boundaryCoefficient, PiLp.toLp_apply,
      BoundaryShear.normalProjection_fix 0 hzero]
  rw [hsame]
  exact BoundaryShear.transformedInverse_mixed_zero_of_posDef 0 (principal point) (hpositive point hmember)

end ConormalBoundaryPatch

end JSPPenrose
