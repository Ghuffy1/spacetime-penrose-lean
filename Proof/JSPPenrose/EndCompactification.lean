module

public import JSPPenrose.EndEscape
public import Mathlib.Topology.Order.Compact

/-!
Compact coordinate truncations when the connected manifold has a nonempty
compact core. The inner boundary of the coordinate exterior attaches to that
core, and each sufficiently far coordinate tail has compact complement.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ENNReal NNReal Topology ContDiff Manifold

theorem isPreconnected_norm_annulus (lower upper : ℝ) (hlower : 0 ≤ lower) :
    IsPreconnected {point : SpatialPoint | lower < ‖point‖ ∧ ‖point‖ < upper} := by
  have hrank : 1 < Module.rank ℝ SpatialPoint :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num [SpatialPoint])
  have hsphere := isPreconnected_sphere hrank (0 : SpatialPoint) 1
  have hproduct := hsphere.prod (isPreconnected_Ioo : IsPreconnected (Ioo lower upper))
  have himage := hproduct.image (fun point : SpatialPoint × ℝ => point.2 • point.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have hequal : (fun point : SpatialPoint × ℝ => point.2 • point.1) ''
      (sphere (0 : SpatialPoint) 1 ×ˢ Ioo lower upper) =
        {point : SpatialPoint | lower < ‖point‖ ∧ ‖point‖ < upper} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨direction, scale⟩, ⟨hdirection, hscale⟩, rfl⟩
      change lower < scale ∧ scale < upper at hscale
      have hnorm : ‖direction‖ = 1 := by
        simpa only [mem_sphere, dist_zero_right] using hdirection
      have hscalePositive : 0 < scale := lt_of_le_of_lt hlower hscale.1
      simpa only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hscalePositive,
        hnorm, mul_one] using hscale
    · intro point hpoint
      have hnormPositive : 0 < ‖point‖ := lt_of_le_of_lt hlower hpoint.1
      have hnorm : ‖point‖ ≠ 0 := hnormPositive.ne'
      refine ⟨(‖point‖⁻¹ • point, ‖point‖), ⟨?_, hpoint⟩, ?_⟩
      · simp [norm_smul, hnorm]
      · simp [smul_smul, hnorm]
  rwa [hequal] at himage

theorem isCompact_norm_band (lower upper : ℝ) :
    IsCompact {point : SpatialPoint | lower ≤ ‖point‖ ∧ ‖point‖ ≤ upper} := by
  apply (isCompact_closedBall (0 : SpatialPoint) upper).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro point hpoint
  change lower ≤ ‖point‖ ∧ ‖point‖ ≤ upper at hpoint
  simpa only [mem_closedBall, dist_zero_right] using hpoint.2

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem outerTail_isOpen (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius ≤ radius) : IsOpen (endChart.outerTail radius) := by
  apply endChart.chart.isOpen_image_symm_of_subset_target
    (isOpen_lt continuous_const continuous_norm)
  intro coordinate hcoordinate
  rw [endChart.chart_target]
  exact lt_of_le_of_lt hradius hcoordinate

theorem outerTail_nonempty (endChart : AsymptoticEnd M) (radius : ℝ) :
    (endChart.outerTail radius).Nonempty := by
  obtain ⟨coordinate, hcoordinate⟩ := NormedSpace.exists_lt_norm ℝ SpatialPoint radius
  exact ⟨endChart.chart.symm coordinate, coordinate, hcoordinate, rfl⟩

variable [T2Space M]

theorem exists_compact_inner_band [ConnectedSpace M] (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) :
    ∃ cutoff > endChart.radius, ∃ container : Set M, IsCompact container ∧
      endChart.compactSet ⊆ container ∧
      endChart.chart.symm '' {coordinate : SpatialPoint |
        endChart.radius < ‖coordinate‖ ∧ ‖coordinate‖ < cutoff} ⊆ container := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hcoreInterior, _⟩ :=
    exists_compact_between endChart.compactSet_isCompact isOpen_univ (subset_univ _)
  have hclosed : IsClosed container := hcontainer.isClosed
  have hfrontierSource : frontier container ⊆ endChart.chart.source := by
    intro point hpoint
    rw [endChart.chart_source]
    intro hcorePoint
    exact hpoint.2 (hcoreInterior hcorePoint)
  have hfrontierCompact : IsCompact (frontier container) :=
    hcontainer.of_isClosed_subset isClosed_frontier hclosed.frontier_subset
  have himageCompact : IsCompact (endChart.chart '' frontier container) :=
    hfrontierCompact.image_of_continuousOn (endChart.chart.continuousOn.mono hfrontierSource)
  obtain ⟨cutoff, hcutoff, hminimum⟩ := himageCompact.exists_forall_le'
    continuous_norm.continuousOn (a := endChart.radius) (by
      rintro coordinate ⟨point, hpoint, rfl⟩
      have htarget := endChart.chart.map_source (hfrontierSource hpoint)
      rwa [endChart.chart_target] at htarget)
  obtain ⟨outerRadius, _, havoids⟩ :=
    endChart.exists_radius_avoiding_compact data hdecay hcontainer
  let band := {coordinate : SpatialPoint | cutoff ≤ ‖coordinate‖ ∧ ‖coordinate‖ ≤ outerRadius}
  have hbandTarget : band ⊆ endChart.chart.target := by
    intro coordinate hcoordinate
    rw [endChart.chart_target]
    exact hcutoff.trans_le hcoordinate.1
  have hbandCompact : IsCompact (endChart.chart.symm '' band) :=
    (isCompact_norm_band cutoff outerRadius).image_of_continuousOn
      (endChart.chart.continuousOn_symm.mono hbandTarget)
  have hcoreNotUniv : endChart.compactSet ≠ univ := by
    obtain ⟨coordinate, hcoordinate⟩ :=
      NormedSpace.exists_lt_norm ℝ SpatialPoint endChart.radius
    have htarget : coordinate ∈ endChart.chart.target := by
      rwa [endChart.chart_target]
    have hsource := endChart.chart.map_target htarget
    rw [endChart.chart_source] at hsource
    intro hequal
    exact hsource (hequal.symm ▸ mem_univ _)
  obtain ⟨corePoint, hcoreFrontier⟩ :=
    nonempty_frontier_iff.mpr ⟨hcore, hcoreNotUniv⟩
  have hcorePoint : corePoint ∈ endChart.compactSet :=
    endChart.compactSet_isCompact.isClosed.frontier_subset hcoreFrontier
  have hsourceClosure : corePoint ∈ closure endChart.chart.source := by
    rw [endChart.chart_source]
    rw [frontier_eq_closure_inter_closure] at hcoreFrontier
    exact hcoreFrontier.2
  have hcoreNotBand : corePoint ∉ endChart.chart.symm '' band := by
    rintro ⟨coordinate, hcoordinate, hequal⟩
    have hsource := endChart.chart.map_target (hbandTarget hcoordinate)
    rw [hequal, endChart.chart_source] at hsource
    exact hsource hcorePoint
  let neighborhood := interior container ∩ (endChart.chart.symm '' band)ᶜ
  have hneighborhoodOpen : IsOpen neighborhood :=
    isOpen_interior.inter hbandCompact.isClosed.isOpen_compl
  have hcoreNeighborhood : corePoint ∈ neighborhood := ⟨hcoreInterior hcorePoint, hcoreNotBand⟩
  obtain ⟨point, hpointNeighborhood, hpointSource⟩ :=
    mem_closure_iff_nhds.mp hsourceClosure neighborhood
      (hneighborhoodOpen.mem_nhds hcoreNeighborhood)
  have hpointUpper : ‖endChart.chart point‖ ≤ outerRadius := by
    by_contra hgreater
    have hnot := havoids (endChart.chart point) (lt_of_not_ge hgreater)
    rw [endChart.chart.left_inv hpointSource] at hnot
    exact hnot (interior_subset hpointNeighborhood.1)
  have hpointLower : endChart.radius < ‖endChart.chart point‖ := by
    have htarget := endChart.chart.map_source hpointSource
    rwa [endChart.chart_target] at htarget
  have hpointSmall : ‖endChart.chart point‖ < cutoff := by
    by_contra hgreater
    apply hpointNeighborhood.2
    exact ⟨endChart.chart point, ⟨le_of_not_gt hgreater, hpointUpper⟩,
      endChart.chart.left_inv hpointSource⟩
  let innerBand := endChart.chart.symm '' {coordinate : SpatialPoint |
    endChart.radius < ‖coordinate‖ ∧ ‖coordinate‖ < cutoff}
  have hinnerTarget : {coordinate : SpatialPoint |
      endChart.radius < ‖coordinate‖ ∧ ‖coordinate‖ < cutoff} ⊆ endChart.chart.target := by
    intro coordinate hcoordinate
    rw [endChart.chart_target]
    exact hcoordinate.1
  have hinnerConnected : IsPreconnected innerBand :=
    (isPreconnected_norm_annulus endChart.radius cutoff endChart.radius_pos.le).image
      endChart.chart.symm (endChart.chart.continuousOn_symm.mono hinnerTarget)
  have hinnerDisjoint : Disjoint innerBand (frontier container) := by
    apply disjoint_left.mpr
    rintro _ ⟨coordinate, hcoordinate, rfl⟩ hfrontier
    have hnorm := hminimum (endChart.chart (endChart.chart.symm coordinate))
      ⟨endChart.chart.symm coordinate, hfrontier, rfl⟩
    rw [endChart.chart.right_inv (hinnerTarget hcoordinate)] at hnorm
    exact (not_lt_of_ge hnorm) hcoordinate.2
  have hinnerSubset : innerBand ⊆ container := by
    rcases preconnected_subset_or_compl_of_disjoint_frontier hclosed hinnerConnected
      hinnerDisjoint with hsubset | hsubset
    · exact hsubset
    · have hpointInner : point ∈ innerBand :=
        ⟨endChart.chart point, ⟨hpointLower, hpointSmall⟩,
          endChart.chart.left_inv hpointSource⟩
      exact False.elim (hsubset hpointInner (interior_subset hpointNeighborhood.1))
  exact ⟨cutoff, hcutoff, container, hcontainer,
    fun point hpoint => interior_subset (hcoreInterior hpoint), hinnerSubset⟩

theorem isCompact_compl_outerTail [ConnectedSpace M] (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) {radius : ℝ}
    (hradius : endChart.radius ≤ radius) : IsCompact (endChart.outerTail radius)ᶜ := by
  obtain ⟨cutoff, hcutoff, container, hcontainer, hcoreSubset, hinnerSubset⟩ :=
    endChart.exists_compact_inner_band data hdecay hcore
  let band := {coordinate : SpatialPoint | cutoff ≤ ‖coordinate‖ ∧ ‖coordinate‖ ≤ radius}
  have hbandTarget : band ⊆ endChart.chart.target := by
    intro coordinate hcoordinate
    rw [endChart.chart_target]
    exact hcutoff.trans_le hcoordinate.1
  have hbandCompact : IsCompact (endChart.chart.symm '' band) :=
    (isCompact_norm_band cutoff radius).image_of_continuousOn
      (endChart.chart.continuousOn_symm.mono hbandTarget)
  apply (hcontainer.union hbandCompact).of_isClosed_subset
    (endChart.outerTail_isOpen hradius).isClosed_compl
  intro point hpoint
  by_cases hpointCore : point ∈ endChart.compactSet
  · exact Or.inl (hcoreSubset hpointCore)
  have hsource : point ∈ endChart.chart.source := by
    rwa [endChart.chart_source]
  have htarget := endChart.chart.map_source hsource
  have hpointLower : endChart.radius < ‖endChart.chart point‖ := by
    rwa [endChart.chart_target] at htarget
  have hpointUpper : ‖endChart.chart point‖ ≤ radius := by
    by_contra hgreater
    exact hpoint ⟨endChart.chart point, lt_of_not_ge hgreater,
      endChart.chart.left_inv hsource⟩
  by_cases hpointSmall : ‖endChart.chart point‖ < cutoff
  · exact Or.inl (hinnerSubset ⟨endChart.chart point, ⟨hpointLower, hpointSmall⟩,
      endChart.chart.left_inv hsource⟩)
  · exact Or.inr ⟨endChart.chart point, ⟨le_of_not_gt hpointSmall, hpointUpper⟩,
      endChart.chart.left_inv hsource⟩

end AsymptoticEnd

end

end JSPPenrose
