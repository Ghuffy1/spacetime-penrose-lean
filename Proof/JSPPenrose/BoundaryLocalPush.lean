module

public import JSPPenrose.BoundaryChartMap

/-!
At any point, a compactly supported coordinate bump gives a smooth family
of global closed embeddings which preserves the interior and moves the
chosen point into the interior for positive small parameters.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure BoundaryLocalPush (center : M) where
  cutoff : SpatialPoint → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_values : ∀ coordinate, cutoff coordinate ∈ Icc (0 : ℝ) 1
  cutoff_center : cutoff ((extChartAt (𝓡∂ 3) center) center) = 1
  radius : ℝ
  radius_pos : 0 < radius
  motionSet : Set M
  motionSet_compact : IsCompact motionSet
  motionSet_source : motionSet ⊆ (extChartAt (𝓡∂ 3) center).source
  cutoff_zero_off : ∀ point ∈ (extChartAt (𝓡∂ 3) center).source, point ∉ motionSet →
    cutoff ((extChartAt (𝓡∂ 3) center) point) = 0
  maps_target : ∀ parameter, 0 ≤ parameter → parameter < radius →
    MapsTo (BoundaryModel.inwardPush cutoff parameter) (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target
  coordinate_regular : ∀ parameter, |parameter| < radius →
    IsHomeomorph (BoundaryModel.inwardPush cutoff parameter) ∧
      ∀ coordinate, (fderiv ℝ (BoundaryModel.inwardPush cutoff parameter) coordinate).IsInvertible

theorem exists_boundaryLocalPush (center : M) : Nonempty (BoundaryLocalPush center) := by
  let chart := extChartAt (𝓡∂ 3) center
  let coordinate := chart center
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) center)
  let bump : ContDiffBump coordinate := {
    rIn := epsilon / 8
    rOut := epsilon / 4
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith
  }
  let coordinateSupport := closedBall coordinate (epsilon / 4) ∩ range (𝓡∂ 3)
  have hrangeClosed : IsClosed (range (𝓡∂ 3)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact isClosed_le continuous_const (by fun_prop)
  have hsupportCompact : IsCompact coordinateSupport :=
    (isCompact_closedBall coordinate (epsilon / 4)).inter_right hrangeClosed
  have hsupportTarget : coordinateSupport ⊆ chart.target := by
    intro point hpoint
    apply hball
    exact ⟨(mem_closedBall.mp hpoint.1).trans_lt (by linarith), hpoint.2⟩
  let motionSet := chart.symm '' coordinateSupport
  have hmotionCompact : IsCompact motionSet :=
    hsupportCompact.image_of_continuousOn
      ((extendedChart center).continuousOn_symm.mono hsupportTarget)
  have hmotionSource : motionSet ⊆ chart.source := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact chart.map_target (hsupportTarget hpoint)
  have hfixed : ∀ point ∈ chart.source, point ∉ motionSet → bump (chart point) = 0 := by
    intro point hpoint houtside
    by_contra hnonzero
    have hnear : chart point ∈ ball coordinate (epsilon / 4) := by
      change chart point ∈ ball coordinate bump.rOut
      rw [← bump.support_eq]
      exact hnonzero
    apply houtside
    exact ⟨chart point, ⟨ball_subset_closedBall hnear,
      extChartAt_target_subset_range center (chart.map_source hpoint)⟩, chart.left_inv hpoint⟩
  obtain ⟨regularRadius, hregularRadius, hregular⟩ :=
    BoundaryModel.exists_inwardPush_regular_interval bump.hasCompactSupport bump.contDiff
  let radius := min (epsilon / 4) regularRadius
  have hradius : 0 < radius := lt_min (by positivity) hregularRadius
  refine ⟨{
    cutoff := bump
    cutoff_smooth := bump.contDiff
    cutoff_values := fun _ => ⟨bump.nonneg, bump.le_one⟩
    cutoff_center := bump.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    radius := radius
    radius_pos := hradius
    motionSet := motionSet
    motionSet_compact := hmotionCompact
    motionSet_source := hmotionSource
    cutoff_zero_off := hfixed
    maps_target := ?_
    coordinate_regular := fun parameter hparameter =>
      hregular parameter (hparameter.trans_le (min_le_right _ _))
  }⟩
  intro parameter hparameter hsmall point hpoint
  by_cases hzero : bump point = 0
  · simpa only [BoundaryModel.inwardPush_of_zero _ _ _ hzero] using hpoint
  · have hnear : dist point coordinate < epsilon / 4 := by
      apply mem_ball.mp
      change point ∈ ball coordinate bump.rOut
      rw [← bump.support_eq]
      exact hzero
    have hdisplacement := BoundaryModel.inwardPush_sub_norm_le (fun x => bump x) parameter point
      ⟨bump.nonneg, bump.le_one⟩
    have hmovement : dist (BoundaryModel.inwardPush (fun x => bump x) parameter point) point ≤ parameter := by
      simpa only [dist_eq_norm, abs_of_nonneg hparameter] using hdisplacement
    have hparameterBound : parameter < epsilon / 4 := hsmall.trans_le (min_le_left _ _)
    apply hball
    refine ⟨?_, BoundaryModel.inwardPush_mem_range _ _ _
      (extChartAt_target_subset_range center hpoint) hparameter bump.nonneg⟩
    apply mem_ball.mpr
    have htriangle := dist_triangle
      (BoundaryModel.inwardPush (fun x => bump x) parameter point) point coordinate
    linarith

namespace BoundaryLocalPush

variable {center : M}

def map (push : BoundaryLocalPush center) (parameter : ℝ) : M → M :=
  boundaryChartMap center (BoundaryModel.inwardPush push.cutoff parameter)

def activeSet (push : BoundaryLocalPush center) : Set M :=
  (extChartAt (𝓡∂ 3) center).source ∩
    {point | 0 < push.cutoff ((extChartAt (𝓡∂ 3) center) point)}

theorem activeSet_isOpen (push : BoundaryLocalPush center) : IsOpen push.activeSet := by
  have hcontinuous : ContinuousOn
      (fun point => push.cutoff ((extChartAt (𝓡∂ 3) center) point))
      (extChartAt (𝓡∂ 3) center).source :=
    push.cutoff_smooth.continuous.comp_continuousOn (extendedChart center).continuousOn
  exact hcontinuous.isOpen_inter_preimage
    (by simpa only [extChartAt_source] using (chartAt (EuclideanHalfSpace 3) center).open_source)
    isOpen_Ioi

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem center_mem_activeSet (push : BoundaryLocalPush center) : center ∈ push.activeSet := by
  refine ⟨mem_extChartAt_source center, ?_⟩
  change 0 < push.cutoff ((extChartAt (𝓡∂ 3) center) center)
  rw [push.cutoff_center]
  norm_num

theorem map_zero (push : BoundaryLocalPush center) (point : M) : push.map 0 point = point := by
  by_cases hpoint : point ∈ (extendedChart center).source
  · rw [map, boundaryChartMap, ChartLocalization.localize_of_mem _ _ hpoint,
      BoundaryModel.inwardPush_zero, (extendedChart center).left_inv hpoint]
  · exact ChartLocalization.localize_of_not_mem _ _ hpoint

theorem map_eq_self_off (push : BoundaryLocalPush center) (parameter : ℝ)
    {point : M} (hpoint : point ∉ push.motionSet) : push.map parameter point = point := by
  apply boundaryChartMap_eq_self_off center _ _ hpoint
  intro other hsource houtside
  exact BoundaryModel.inwardPush_of_zero _ _ _ (push.cutoff_zero_off other hsource houtside)

theorem map_contMDiff [T2Space M] (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 ≤ parameter) (hsmall : parameter < push.radius) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (push.map parameter) := by
  apply boundaryChartMap_contMDiff center _ (BoundaryModel.inwardPush_contDiff push.cutoff_smooth parameter)
    (push.maps_target parameter hparameter hsmall) push.motionSet_compact push.motionSet_source
  intro point hsource houtside
  exact BoundaryModel.inwardPush_of_zero _ _ _ (push.cutoff_zero_off point hsource houtside)

theorem map_isClosedEmbedding [T2Space M] (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 ≤ parameter) (hsmall : parameter < push.radius) :
    IsClosedEmbedding (push.map parameter) := by
  have hregular := push.coordinate_regular parameter (by rwa [abs_of_nonneg hparameter])
  apply boundaryChartMap_isClosedEmbedding center _ hregular.1.continuous hregular.1.injective
    (push.maps_target parameter hparameter hsmall) push.motionSet_compact push.motionSet_source
  intro point hsource houtside
  exact BoundaryModel.inwardPush_of_zero _ _ _ (push.cutoff_zero_off point hsource houtside)

theorem map_preserves_interior (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 ≤ parameter) (hsmall : parameter < push.radius)
    {point : M} (hpoint : (𝓡∂ 3).IsInteriorPoint point) :
    (𝓡∂ 3).IsInteriorPoint (push.map parameter point) := by
  apply boundaryChartMap_preserves_interior center _ (push.maps_target parameter hparameter hsmall) _ hpoint
  intro coordinate hcoordinate
  exact BoundaryModel.inwardPush_preserves_interior _ _ _ hcoordinate.2 hparameter
    (push.cutoff_values coordinate).1

theorem map_activeSet_isInterior (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 < parameter) (hsmall : parameter < push.radius)
    {point : M} (hpoint : point ∈ push.activeSet) :
    (𝓡∂ 3).IsInteriorPoint (push.map parameter point) := by
  apply boundaryChartMap_isInterior_of_coordinates center _
    (push.maps_target parameter hparameter.le hsmall) hpoint.1
  exact BoundaryModel.inwardPush_mem_interior _ _ _
    (extChartAt_target_subset_range center ((extChartAt (𝓡∂ 3) center).map_source hpoint.1))
    hparameter hpoint.2

theorem map_isInterior_or_eq (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 < parameter) (hsmall : parameter < push.radius) (point : M) :
    (𝓡∂ 3).IsInteriorPoint (push.map parameter point) ∨ push.map parameter point = point := by
  by_cases hsource : point ∈ (extChartAt (𝓡∂ 3) center).source
  · by_cases hpositive : 0 < push.cutoff ((extChartAt (𝓡∂ 3) center) point)
    · exact Or.inl (push.map_activeSet_isInterior hparameter hsmall ⟨hsource, hpositive⟩)
    · right
      have hzero : push.cutoff ((extChartAt (𝓡∂ 3) center) point) = 0 :=
        le_antisymm (le_of_not_gt hpositive) (push.cutoff_values _).1
      change push.cutoff ((extendedChart center) point) = 0 at hzero
      rw [map, boundaryChartMap, ChartLocalization.localize_of_mem (extendedChart center) _ hsource,
        BoundaryModel.inwardPush_of_zero _ _ _ hzero, (extendedChart center).left_inv hsource]
  · exact Or.inr (ChartLocalization.localize_of_not_mem (extendedChart center) _ hsource)

theorem map_center_isInterior (push : BoundaryLocalPush center) {parameter : ℝ}
    (hparameter : 0 < parameter) (hsmall : parameter < push.radius) :
    (𝓡∂ 3).IsInteriorPoint (push.map parameter center) := by
  apply boundaryChartMap_isInterior_of_coordinates center _ (push.maps_target parameter hparameter.le hsmall)
    (mem_extChartAt_source center)
  apply BoundaryModel.inwardPush_mem_interior _ _ _
    (extChartAt_target_subset_range center ((extChartAt (𝓡∂ 3) center).map_source (mem_extChartAt_source center)))
    hparameter
  rw [push.cutoff_center]
  norm_num

end BoundaryLocalPush

end

end JSPPenrose
