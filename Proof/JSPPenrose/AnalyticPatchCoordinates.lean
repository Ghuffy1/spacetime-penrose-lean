module

public import JSPPenrose.RefinedCoordinateCover
public import JSPPenrose.ShearedScalarWeakForm

/-!
Interior Euclidean balls and regular sheared boundary half-balls give an
actual analytic patch family on the manifold. Their coordinate changes
from the extended atlas are smooth on every subordinate compact region.
The scalar pullback identities apply to every function before estimates
or an exhaustion sequence are chosen.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure InteriorScalarPatch (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  center : M
  isInterior : (𝓡∂ 3).IsInteriorPoint center
  outerRadius : ℝ
  outerRadius_pos : 0 < outerRadius
  closedBall_subset_target : closedBall
    ((interiorSmoothCoordinateChart center).chart center) outerRadius ⊆
      (interiorSmoothCoordinateChart center).chart.target

structure BoundaryScalarPatch (data : SmoothInitialData M) where
  center : BoundaryPoint M
  change : OpenPartialHomeomorph SpatialPoint SpatialPoint
  formula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
    (BoundaryShear.boundaryCoefficient 0
      (fun point => (BoundaryPoint.metricInBoundaryCoordinates center data point)⁻¹))
  forward_smooth : ContDiffOn ℝ ∞ change change.source
  inverse_smooth : ContDiffOn ℝ ∞ change.symm change.target
  coefficient_smooth : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
    (fun point => (BoundaryPoint.metricInBoundaryCoordinates center data point)⁻¹)) change.source
  maps_halfSpace : MapsTo change (change.source ∩ range (𝓡∂ 3))
    (extChartAt (𝓡∂ 3) center.val).target
  outerRadius : ℝ
  outerRadius_pos : 0 < outerRadius
  closedBall_subset_source : closedBall (extChartAt (𝓡∂ 3) center.val center.val) outerRadius ⊆
    change.source

structure ScalarAnalyticCoordinates (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  center : M
  domain : Set M
  target : Set SpatialPoint
  coordinate : M → SpatialPoint
  parametrization : SpatialPoint → M
  modelDomain : Set SpatialPoint
  target_subset_model : target ⊆ modelDomain
  target_nhdsWithin_center : target ∈ 𝓝[modelDomain] (coordinate center)
  domain_open : IsOpen domain
  center_mem_domain : center ∈ domain
  coordinate_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ coordinate domain
  parametrization_smooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ parametrization target
  coordinate_mapsTo : MapsTo coordinate domain target
  parametrization_coordinate : ∀ point ∈ domain, parametrization (coordinate point) = point
  coordinate_parametrization : ∀ point ∈ target, coordinate (parametrization point) = point

namespace InteriorScalarPatch

def base (patch : InteriorScalarPatch M) : SpatialPoint :=
  (interiorSmoothCoordinateChart patch.center).chart patch.center

def radius (patch : InteriorScalarPatch M) : ℝ := patch.outerRadius / 8

theorem radius_pos (patch : InteriorScalarPatch M) : 0 < patch.radius :=
  div_pos patch.outerRadius_pos (by norm_num)

theorem radius_le_outerRadius (patch : InteriorScalarPatch M) : patch.radius ≤ patch.outerRadius := by
  dsimp only [radius]
  nlinarith [patch.outerRadius_pos]

def coordinates (patch : InteriorScalarPatch M) : ScalarAnalyticCoordinates M where
  center := patch.center
  domain := (interiorSmoothCoordinateChart patch.center).chart.source ∩
    (interiorSmoothCoordinateChart patch.center).chart ⁻¹'
      ball ((interiorSmoothCoordinateChart patch.center).chart patch.center) patch.radius
  target := closedBall ((interiorSmoothCoordinateChart patch.center).chart patch.center) patch.radius
  coordinate := (interiorSmoothCoordinateChart patch.center).chart
  parametrization := (interiorSmoothCoordinateChart patch.center).chart.symm
  modelDomain := univ
  target_subset_model := subset_univ _
  target_nhdsWithin_center := mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ patch.radius_pos)
  domain_open := (interiorSmoothCoordinateChart patch.center).chart.isOpen_inter_preimage isOpen_ball
  center_mem_domain := ⟨mem_interiorSmoothCoordinateChart_source patch.isInterior,
    mem_ball_self patch.radius_pos⟩
  coordinate_smooth := (interiorSmoothCoordinateChart patch.center).chart_smooth.mono inter_subset_left
  parametrization_smooth :=
    (interiorSmoothCoordinateChart patch.center).inverse_smooth.mono
      ((closedBall_subset_closedBall patch.radius_le_outerRadius).trans patch.closedBall_subset_target)
  coordinate_mapsTo := fun _ hpoint => ball_subset_closedBall hpoint.2
  parametrization_coordinate := fun _ hpoint =>
    (interiorSmoothCoordinateChart patch.center).chart.left_inv hpoint.1
  coordinate_parametrization := fun _ hpoint =>
    (interiorSmoothCoordinateChart patch.center).chart.right_inv
      (patch.closedBall_subset_target (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint))

theorem exists_centered (point : M) (hpoint : (𝓡∂ 3).IsInteriorPoint point) :
    ∃ patch : InteriorScalarPatch M, patch.center = point := by
  have hsource := mem_interiorSmoothCoordinateChart_source hpoint
  have htarget := (interiorSmoothCoordinateChart point).chart.map_source hsource
  obtain ⟨radius, hradius, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((interiorSmoothCoordinateChart point).chart.open_target.mem_nhds htarget)
  exact ⟨⟨point, hpoint, radius, hradius, hball⟩, rfl⟩

end InteriorScalarPatch

namespace BoundaryScalarPatch

def radius {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) : ℝ :=
  patch.outerRadius / 8

theorem radius_pos {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    0 < patch.radius := div_pos patch.outerRadius_pos (by norm_num)

theorem radius_le_outerRadius {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    patch.radius ≤ patch.outerRadius := by
  dsimp only [radius]
  nlinarith [patch.outerRadius_pos]

def coefficient {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    SpatialPoint → SpatialPoint :=
  BoundaryShear.boundaryCoefficient 0
    (fun point => (BoundaryPoint.metricInBoundaryCoordinates patch.center data point)⁻¹)

def base {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) : SpatialPoint :=
  extChartAt (𝓡∂ 3) patch.center.val patch.center.val

theorem change_normal {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (point : SpatialPoint) : patch.change point 0 = point 0 := by
  rw [patch.formula]
  exact BoundaryShear.shearMap_normal 0 _ (BoundaryShear.boundaryCoefficient_normal 0 _) point

theorem inverse_normal {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    {point : SpatialPoint} (hpoint : point ∈ patch.change.target) :
    patch.change.symm point 0 = point 0 := by
  have h := patch.change_normal (patch.change.symm point)
  rw [patch.change.right_inv hpoint] at h
  exact h.symm

theorem base_mem_source {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    patch.base ∈ patch.change.source :=
  patch.closedBall_subset_source (mem_closedBall_self patch.outerRadius_pos.le)

theorem change_base {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    patch.change patch.base = patch.base := by
  rw [patch.formula]
  apply BoundaryShear.shearMap_fix_interface
  exact BoundaryPoint.height_on_boundary patch.center patch.center
    (_root_.mem_chart_source (EuclideanHalfSpace 3) patch.center.val)

theorem base_normal {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    patch.base 0 = 0 :=
  BoundaryPoint.height_on_boundary patch.center patch.center
    (_root_.mem_chart_source (EuclideanHalfSpace 3) patch.center.val)

theorem base_mem_target {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    patch.base ∈ patch.change.target := by
  have h := patch.change.map_source patch.base_mem_source
  rwa [patch.change_base] at h

theorem inverse_base {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    patch.change.symm patch.base = patch.base := by
  have h := patch.change.left_inv patch.base_mem_source
  rwa [patch.change_base] at h

def coordinates {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    ScalarAnalyticCoordinates M where
  center := patch.center.val
  domain := (extChartAt (𝓡∂ 3) patch.center.val).source ∩
    (extChartAt (𝓡∂ 3) patch.center.val) ⁻¹'
      (patch.change.target ∩ patch.change.symm ⁻¹' ball patch.base patch.radius)
  target := closedBall patch.base patch.radius ∩ range (𝓡∂ 3)
  coordinate := patch.change.symm ∘ extChartAt (𝓡∂ 3) patch.center.val
  parametrization := BoundaryPoint.shearParametrization patch.center patch.coefficient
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
    · simpa only [extChartAt_source] using
        (chartAt (EuclideanHalfSpace 3) patch.center.val).open_source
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
    have hcomposition := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) patch.center.val).comp
      hforward (fun _ hpoint => patch.maps_halfSpace
        ⟨patch.closedBall_subset_source
          (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1), hpoint.2⟩)
    simpa only [BoundaryPoint.shearParametrization, coefficient, patch.formula] using hcomposition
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
      (BoundaryShear.shearMap 0 patch.coefficient
        (patch.change.symm (extChartAt (𝓡∂ 3) patch.center.val point))) = point
    have hformula : (patch.change : SpatialPoint → SpatialPoint) =
        BoundaryShear.shearMap 0 patch.coefficient := patch.formula
    rw [← hformula, patch.change.right_inv hpoint.2.1,
      (extChartAt (𝓡∂ 3) patch.center.val).left_inv hpoint.1]
  coordinate_parametrization := by
    intro point hpoint
    have hsource := patch.closedBall_subset_source
      (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1)
    have htarget := patch.maps_halfSpace ⟨hsource, hpoint.2⟩
    have hformula : (patch.change : SpatialPoint → SpatialPoint) =
        BoundaryShear.shearMap 0 patch.coefficient := patch.formula
    change patch.change.symm ((extChartAt (𝓡∂ 3) patch.center.val)
      ((extChartAt (𝓡∂ 3) patch.center.val).symm
        (BoundaryShear.shearMap 0 patch.coefficient point))) = point
    rw [← hformula, (extChartAt (𝓡∂ 3) patch.center.val).right_inv htarget,
      patch.change.left_inv hsource]

theorem exists_centered (data : SmoothInitialData M) (point : BoundaryPoint M) :
    ∃ patch : BoundaryScalarPatch data, patch.center = point := by
  obtain ⟨change, hbaseSource, _hbaseTarget, hformula, hforward, hinverse, hcoefficient, hmaps⟩ :=
    BoundaryPoint.exists_regular_boundary_shear_chart point data
  obtain ⟨radius, hradius, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (change.open_source.mem_nhds hbaseSource)
  exact ⟨⟨point, change, hformula, hforward, hinverse, hcoefficient, hmaps,
    radius, hradius, hball⟩, rfl⟩

end BoundaryScalarPatch

abbrev ScalarAnalyticPatchLabel (data : SmoothInitialData M) :=
  InteriorScalarPatch M ⊕ BoundaryScalarPatch data

namespace ScalarAnalyticPatchLabel

def coordinates {data : SmoothInitialData M} (patch : ScalarAnalyticPatchLabel data) :
    ScalarAnalyticCoordinates M :=
  Sum.elim InteriorScalarPatch.coordinates BoundaryScalarPatch.coordinates patch

theorem exists_centered (data : SmoothInitialData M) (point : M) :
    ∃ patch : ScalarAnalyticPatchLabel data, patch.coordinates.center = point := by
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint point with hinterior | hboundary
  · obtain ⟨patch, hcenter⟩ := InteriorScalarPatch.exists_centered point hinterior
    exact ⟨Sum.inl patch, hcenter⟩
  · let point' : BoundaryPoint M := ⟨point, hboundary⟩
    obtain ⟨patch, hcenter⟩ := BoundaryScalarPatch.exists_centered data point'
    refine ⟨Sum.inr patch, ?_⟩
    change patch.center.val = point
    rw [hcenter]

theorem exists_containing (data : SmoothInitialData M) (point : M) :
    ∃ patch : ScalarAnalyticPatchLabel data, point ∈ patch.coordinates.domain := by
  obtain ⟨patch, hcenter⟩ := exists_centered data point
  exact ⟨patch, hcenter ▸ patch.coordinates.center_mem_domain⟩

theorem inner_region_regular {data : SmoothInitialData M} (patch : ScalarAnalyticPatchLabel data)
    {radius : ℝ} (hradius : 0 < radius) :
    let region := closedBall (patch.coordinates.coordinate patch.coordinates.center) radius ∩
      patch.coordinates.modelDomain
    IsCompact region ∧ Convex ℝ region ∧ UniqueDiffOn ℝ region := by
  rcases patch with interiorPatch | boundaryPatch
  · change IsCompact (closedBall interiorPatch.base radius ∩ univ) ∧
      Convex ℝ (closedBall interiorPatch.base radius ∩ univ) ∧
      UniqueDiffOn ℝ (closedBall interiorPatch.base radius ∩ univ)
    simp only [inter_univ]
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    refine ⟨interiorPatch.base, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hradius)
  · change IsCompact (closedBall (boundaryPatch.change.symm boundaryPatch.base) radius ∩ range (𝓡∂ 3)) ∧
      Convex ℝ (closedBall (boundaryPatch.change.symm boundaryPatch.base) radius ∩ range (𝓡∂ 3)) ∧
      UniqueDiffOn ℝ (closedBall (boundaryPatch.change.symm boundaryPatch.base) radius ∩ range (𝓡∂ 3))
    rw [boundaryPatch.inverse_base]
    refine ⟨(isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range,
      (convex_closedBall _ _).inter (𝓡∂ 3).convex_range, ?_⟩
    apply uniqueDiffOn_closedBall_inter_halfSpace _ hradius
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact boundaryPatch.base_normal.ge

end ScalarAnalyticPatchLabel

namespace ScalarAnalyticCoordinates

def transition (patch : ScalarAnalyticCoordinates M) (center : M) : SpatialPoint → SpatialPoint :=
  patch.coordinate ∘ (extChartAt (𝓡∂ 3) center).symm

def reverseTransition (patch : ScalarAnalyticCoordinates M) (center : M) : SpatialPoint → SpatialPoint :=
  extChartAt (𝓡∂ 3) center ∘ patch.parametrization

theorem transition_contDiffOn (patch : ScalarAnalyticCoordinates M) (center : M)
    {region : Set SpatialPoint} (htarget : region ⊆ (extChartAt (𝓡∂ 3) center).target)
    (hdomain : MapsTo (extChartAt (𝓡∂ 3) center).symm region patch.domain) :
    ContDiffOn ℝ ∞ (patch.transition center) region :=
  (patch.coordinate_smooth.comp
    ((contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center).mono htarget) hdomain).contDiffOn

theorem transition_mapsTo (patch : ScalarAnalyticCoordinates M) (center : M)
    {region : Set SpatialPoint}
    (hdomain : MapsTo (extChartAt (𝓡∂ 3) center).symm region patch.domain) :
    MapsTo (patch.transition center) region patch.target :=
  fun _ hpoint => patch.coordinate_mapsTo (hdomain hpoint)

theorem scalar_transition_eqOn (patch : ScalarAnalyticCoordinates M) (center : M)
    {region : Set SpatialPoint}
    (hdomain : MapsTo (extChartAt (𝓡∂ 3) center).symm region patch.domain)
    (function : M → ℝ) :
    EqOn (function ∘ (extChartAt (𝓡∂ 3) center).symm)
      ((function ∘ patch.parametrization) ∘ patch.transition center) region := by
  intro point hpoint
  change function ((extChartAt (𝓡∂ 3) center).symm point) =
    function (patch.parametrization (patch.coordinate ((extChartAt (𝓡∂ 3) center).symm point)))
  rw [patch.parametrization_coordinate _ (hdomain hpoint)]

theorem reverseTransition_contDiffOn (patch : ScalarAnalyticCoordinates M) (center : M)
    {region : Set SpatialPoint} (hregion : region ⊆ patch.target)
    (hsource : MapsTo patch.parametrization region (extChartAt (𝓡∂ 3) center).source) :
    ContDiffOn ℝ ∞ (patch.reverseTransition center) region := by
  have houter : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ (extChartAt (𝓡∂ 3) center)
      (extChartAt (𝓡∂ 3) center).source := by
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := center) (n := ∞))
  exact (houter.comp (patch.parametrization_smooth.mono hregion) hsource).contDiffOn

theorem reverseTransition_transition (patch : ScalarAnalyticCoordinates M) (center : M)
    {point : SpatialPoint} (htarget : point ∈ (extChartAt (𝓡∂ 3) center).target)
    (hdomain : (extChartAt (𝓡∂ 3) center).symm point ∈ patch.domain) :
    patch.reverseTransition center (patch.transition center point) = point := by
  change extChartAt (𝓡∂ 3) center
    (patch.parametrization (patch.coordinate ((extChartAt (𝓡∂ 3) center).symm point))) = point
  rw [patch.parametrization_coordinate _ hdomain, (extChartAt (𝓡∂ 3) center).right_inv htarget]

theorem transition_reverseTransition (patch : ScalarAnalyticCoordinates M) (center : M)
    {point : SpatialPoint} (hpoint : point ∈ patch.target)
    (hsource : patch.parametrization point ∈ (extChartAt (𝓡∂ 3) center).source) :
    patch.transition center (patch.reverseTransition center point) = point := by
  change patch.coordinate ((extChartAt (𝓡∂ 3) center).symm
    (extChartAt (𝓡∂ 3) center (patch.parametrization point))) = point
  rw [(extChartAt (𝓡∂ 3) center).left_inv hsource,
    patch.coordinate_parametrization _ hpoint]

theorem scalar_reverseTransition_eqOn (patch : ScalarAnalyticCoordinates M) (center : M)
    {region : Set SpatialPoint}
    (hsource : MapsTo patch.parametrization region (extChartAt (𝓡∂ 3) center).source)
    (function : M → ℝ) :
    EqOn (function ∘ patch.parametrization)
      ((function ∘ (extChartAt (𝓡∂ 3) center).symm) ∘ patch.reverseTransition center) region := by
  intro point hpoint
  change function (patch.parametrization point) =
    function ((extChartAt (𝓡∂ 3) center).symm
      (extChartAt (𝓡∂ 3) center (patch.parametrization point)))
  rw [(extChartAt (𝓡∂ 3) center).left_inv (hsource hpoint)]

theorem exists_inner_target_in_neighborhood (patch : ScalarAnalyticCoordinates M)
    (neighborhood : Set M) (hneighborhood : neighborhood ∈ 𝓝 patch.center) :
    ∃ radius > (0 : ℝ),
      closedBall (patch.coordinate patch.center) radius ∩ patch.modelDomain ⊆ patch.target ∧
      MapsTo patch.parametrization
        (closedBall (patch.coordinate patch.center) radius ∩ patch.modelDomain) neighborhood := by
  have hbase := patch.coordinate_mapsTo patch.center_mem_domain
  have hcontinuous : ContinuousWithinAt patch.parametrization patch.modelDomain
      (patch.coordinate patch.center) :=
    (patch.parametrization_smooth.continuousOn _ hbase).mono_of_mem_nhdsWithin
      patch.target_nhdsWithin_center
  have hpreimage : patch.parametrization ⁻¹' neighborhood ∈
      𝓝[patch.modelDomain] (patch.coordinate patch.center) := by
    apply hcontinuous.preimage_mem_nhdsWithin
    simpa only [patch.parametrization_coordinate _ patch.center_mem_domain] using hneighborhood
  obtain ⟨radius, hradius, hsubset⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_closedBall patch.modelDomain).mem_iff.mp
      (inter_mem patch.target_nhdsWithin_center hpreimage)
  exact ⟨radius, hradius, fun _ hpoint => (hsubset hpoint).1,
    fun _ hpoint => (hsubset hpoint).2⟩

theorem exists_inner_target_in_extChart_region (patch : ScalarAnalyticCoordinates M)
    (center : M) (hsource : patch.center ∈ (extChartAt (𝓡∂ 3) center).source)
    {region : Set SpatialPoint}
    (hregion : region ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) center patch.center)) :
    ∃ radius > (0 : ℝ),
      let inner := closedBall (patch.coordinate patch.center) radius ∩ patch.modelDomain
      inner ⊆ patch.target ∧
      MapsTo patch.parametrization inner (extChartAt (𝓡∂ 3) center).source ∧
      MapsTo (patch.reverseTransition center) inner region ∧
      ContDiffOn ℝ 2 (patch.reverseTransition center) inner := by
  have hpreimage : (extChartAt (𝓡∂ 3) center) ⁻¹' region ∈ 𝓝 patch.center := by
    have h := hregion
    rw [← map_extChartAt_nhds' hsource] at h
    exact h
  obtain ⟨radius, hradius, htarget, hmaps⟩ := patch.exists_inner_target_in_neighborhood
    ((extChartAt (𝓡∂ 3) center).source ∩ (extChartAt (𝓡∂ 3) center) ⁻¹' region)
    (inter_mem (extChartAt_source_mem_nhds' hsource) hpreimage)
  have hsourceMaps : MapsTo patch.parametrization
      (closedBall (patch.coordinate patch.center) radius ∩ patch.modelDomain)
      (extChartAt (𝓡∂ 3) center).source := fun _ hpoint => (hmaps hpoint).1
  exact ⟨radius, hradius, htarget, hsourceMaps, fun _ hpoint => (hmaps hpoint).2,
    (patch.reverseTransition_contDiffOn center htarget hsourceMaps).of_le (by simp)⟩

theorem scalar_contDiffOn {n : ℕ∞ω} (hn : n ≤ ∞) (patch : ScalarAnalyticCoordinates M)
    (function : M → ℝ)
    (hfunction : ∀ point ∈ patch.target,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) n function (patch.parametrization point)) :
    ContDiffOn ℝ n (function ∘ patch.parametrization) patch.target := by
  intro point hpoint
  exact ((hfunction point hpoint).comp_contMDiffWithinAt point
    ((patch.parametrization_smooth.of_le hn) point hpoint)).contDiffWithinAt

end ScalarAnalyticCoordinates

theorem exists_local_analytic_patch_in_extChart_region
    (data : SmoothInitialData M) (point center : M)
    (hsource : point ∈ (extChartAt (𝓡∂ 3) center).source)
    {region : Set SpatialPoint}
    (hregion : region ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) center point)) :
    ∃ patch : ScalarAnalyticPatchLabel data, patch.coordinates.center = point ∧
      ∃ radius > (0 : ℝ),
        let inner := closedBall (patch.coordinates.coordinate point) radius ∩
          patch.coordinates.modelDomain
        IsCompact inner ∧ Convex ℝ inner ∧ UniqueDiffOn ℝ inner ∧
        inner ⊆ patch.coordinates.target ∧
        MapsTo patch.coordinates.parametrization inner (extChartAt (𝓡∂ 3) center).source ∧
        MapsTo (patch.coordinates.reverseTransition center) inner region ∧
        ContDiffOn ℝ 2 (patch.coordinates.reverseTransition center) inner := by
  obtain ⟨patch, hcenter⟩ := ScalarAnalyticPatchLabel.exists_centered data point
  have hsource' : patch.coordinates.center ∈ (extChartAt (𝓡∂ 3) center).source := by
    simpa only [hcenter] using hsource
  have hregion' : region ∈ 𝓝[range (𝓡∂ 3)]
      (extChartAt (𝓡∂ 3) center patch.coordinates.center) := by
    simpa only [hcenter] using hregion
  obtain ⟨radius, hradius, htarget, hmaps, hreverse, hsmooth⟩ :=
    patch.coordinates.exists_inner_target_in_extChart_region center hsource' hregion'
  obtain ⟨hcompact, hconvex, hunique⟩ := patch.inner_region_regular hradius
  refine ⟨patch, hcenter, radius, hradius, ?_⟩
  simpa only [hcenter] using
    And.intro hcompact (And.intro hconvex (And.intro hunique
      (And.intro htarget (And.intro hmaps (And.intro hreverse hsmooth)))))

theorem scalar_contDiffOn_extChart_region {n : ℕ∞ω} (hn : n ≤ ∞)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) n function)
    (center : M) {region : Set SpatialPoint}
    (htarget : region ⊆ (extChartAt (𝓡∂ 3) center).target) :
    ContDiffOn ℝ n (function ∘ (extChartAt (𝓡∂ 3) center).symm) region := by
  have hinverse := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center).of_le
    hn
  exact (hfunction.comp_contMDiffOn (hinverse.mono htarget)).contDiffOn

namespace AsymptoticEnd

theorem exists_countable_interior_sheared_coordinate_cover
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    ∃ centers : Set M, centers.Countable ∧
      ∃ assigned : centers → ScalarAnalyticPatchLabel data, ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ patch, MapsTo (extChartAt (𝓡∂ 3) patch.val).symm
        (region patch) (assigned patch).coordinates.domain) ∧
      (∀ patch, ContDiffOn ℝ 2 ((assigned patch).coordinates.transition patch.val) (region patch)) ∧
      (∀ patch, MapsTo ((assigned patch).coordinates.transition patch.val)
        (region patch) (assigned patch).coordinates.target) ∧
      (∀ patch (function : M → ℝ),
        EqOn (function ∘ (extChartAt (𝓡∂ 3) patch.val).symm)
          ((function ∘ (assigned patch).coordinates.parametrization) ∘
            (assigned patch).coordinates.transition patch.val) (region patch)) ∧
      ∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point) := by
  obtain ⟨centers, hcountable, assigned, radius, _hradius, hcompact, hconvex, hunique,
      htarget, hdomain, hcover⟩ :=
    endChart.exists_countable_coordinate_cover_subordinate_to_analytic_patches
      (fun patch : ScalarAnalyticPatchLabel data => patch.coordinates.domain)
      (fun patch => patch.coordinates.domain_open) (ScalarAnalyticPatchLabel.exists_containing data)
  let region := fun patch : centers =>
    closedBall (extChartAt (𝓡∂ 3) patch.val patch.val) (radius patch) ∩ range (𝓡∂ 3)
  refine ⟨centers, hcountable, assigned, region, hcompact, hconvex, hunique, htarget,
    hdomain, ?_, ?_, ?_, hcover⟩
  · exact fun patch => ((assigned patch).coordinates.transition_contDiffOn patch.val
      (htarget patch) (hdomain patch)).of_le (by simp)
  · exact fun patch => (assigned patch).coordinates.transition_mapsTo patch.val (hdomain patch)
  · exact fun patch function =>
      (assigned patch).coordinates.scalar_transition_eqOn patch.val (hdomain patch) function

end AsymptoticEnd

end

end JSPPenrose
