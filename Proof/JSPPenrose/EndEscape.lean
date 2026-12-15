module

public import JSPPenrose.BoundaryEndDirection
public import JSPPenrose.AsymptoticLimits
public import JSPPenrose.CoordinateVolumeFormula
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Group.Measure

/-!
The asymptotic coordinates escape every compact subset of the original
manifold. Connected exterior regions have infinite intrinsic volume,
whereas compact subsets have finite intrinsic volume.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ENNReal NNReal Topology ContDiff Manifold

theorem isPreconnected_norm_exterior (radius : ℝ) (hradius : 0 ≤ radius) :
    IsPreconnected {point : SpatialPoint | radius < ‖point‖} := by
  have hrank : 1 < Module.rank ℝ SpatialPoint :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num [SpatialPoint])
  have hsphere := isPreconnected_sphere hrank (0 : SpatialPoint) 1
  have hproduct := hsphere.prod (isPreconnected_Ioi : IsPreconnected (Ioi radius))
  have himage := hproduct.image (fun point : SpatialPoint × ℝ => point.2 • point.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have hequal : (fun point : SpatialPoint × ℝ => point.2 • point.1) ''
      (sphere (0 : SpatialPoint) 1 ×ˢ Ioi radius) = {point : SpatialPoint | radius < ‖point‖} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨direction, scale⟩, ⟨hdirection, hscale⟩, rfl⟩
      change radius < scale at hscale
      have hnorm : ‖direction‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hdirection
      have hscalePositive : 0 < scale := lt_of_le_of_lt hradius hscale
      change radius < ‖scale • direction‖
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hscalePositive, hnorm, mul_one] using hscale
    · intro point hpoint
      have hnormPositive : 0 < ‖point‖ := lt_of_le_of_lt hradius hpoint
      have hnorm : ‖point‖ ≠ 0 := hnormPositive.ne'
      refine ⟨(‖point‖⁻¹ • point, ‖point‖), ⟨?_, hpoint⟩, ?_⟩
      · simp [norm_smul, hnorm]
      · simp [smul_smul, hnorm]
  rwa [hequal] at himage

theorem volume_norm_exterior (radius : ℝ) :
    (volume : Measure SpatialPoint) {point | radius < ‖point‖} = ⊤ := by
  have hequal : {point : SpatialPoint | radius < ‖point‖} = (closedBall 0 radius)ᶜ := by
    ext point
    simp only [mem_ofPred_eq, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  have hfinite : (volume : Measure SpatialPoint) (closedBall 0 radius) ≠ ⊤ :=
    (isCompact_closedBall (0 : SpatialPoint) radius).measure_lt_top.ne
  rw [hequal, measure_compl isClosed_closedBall.measurableSet hfinite,
    measure_univ_of_isAddLeftInvariant]
  exact ENNReal.top_sub hfinite

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def outerTail (endChart : AsymptoticEnd M) (radius : ℝ) : Set M :=
  endChart.chart.symm '' {point : SpatialPoint | radius < ‖point‖}

theorem outerTail_subset_source (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius ≤ radius) : endChart.outerTail radius ⊆ endChart.chart.source := by
  rintro _ ⟨coordinate, hcoordinate, rfl⟩
  apply endChart.chart.map_target
  rw [endChart.chart_target]
  exact lt_of_le_of_lt hradius hcoordinate

theorem outerTail_isPreconnected (endChart : AsymptoticEnd M) {radius : ℝ}
    (hradius : endChart.radius ≤ radius) : IsPreconnected (endChart.outerTail radius) := by
  apply (isPreconnected_norm_exterior radius (le_trans endChart.radius_pos.le hradius)).image
  apply endChart.chart.continuousOn_symm.mono
  intro coordinate hcoordinate
  rw [endChart.chart_target]
  exact lt_of_le_of_lt hradius hcoordinate

variable [T2Space M]

theorem outerTail_volume_eq_top (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {radius : ℝ} (hradius : endChart.radius ≤ radius)
    (hdensity : ∀ coordinate : SpatialPoint, radius < ‖coordinate‖ →
      (1 / 2 : ℝ) ≤ endChart.volumeDensity data coordinate) :
    data.volume (endChart.outerTail radius) = ⊤ := by
  have hmeasurable : MeasurableSet {point : SpatialPoint | radius < ‖point‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have htarget : {point : SpatialPoint | radius < ‖point‖} ⊆ endChart.chart.target := by
    intro coordinate hcoordinate
    rw [endChart.chart_target]
    exact lt_of_le_of_lt hradius hcoordinate
  rw [outerTail, endChart.volume_image_inverse data hmeasurable htarget]
  apply le_antisymm le_top
  calc
    ⊤ = ∫⁻ _ in {point : SpatialPoint | radius < ‖point‖}, (1 / 2 : ℝ≥0∞) := by
      rw [setLIntegral_const, volume_norm_exterior]
      norm_num
    _ ≤ ∫⁻ coordinate in {point : SpatialPoint | radius < ‖point‖},
        ENNReal.ofReal (endChart.volumeDensity data coordinate) := by
      apply setLIntegral_mono' hmeasurable
      intro coordinate hcoordinate
      simpa using ENNReal.ofReal_le_ofReal (hdensity coordinate hcoordinate)

theorem exists_radius_avoiding_compact (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) {compactSet : Set M} (hcompact : IsCompact compactSet) :
    ∃ radius > (0 : ℝ), ∀ coordinate : SpatialPoint, radius < ‖coordinate‖ →
      endChart.chart.symm coordinate ∉ compactSet := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hinside, _⟩ :=
    exists_compact_between (endChart.compactSet_isCompact.union hcompact) isOpen_univ (subset_univ _)
  have hclosed : IsClosed container := hcontainer.isClosed
  have hfrontierCompact : IsCompact (frontier container) :=
    hcontainer.of_isClosed_subset isClosed_frontier hclosed.frontier_subset
  have hfrontierSource : frontier container ⊆ endChart.chart.source := by
    intro point hpoint
    rw [endChart.chart_source]
    intro hcore
    change point ∈ closure container \ interior container at hpoint
    exact hpoint.2 (hinside (Or.inl hcore))
  have himageCompact : IsCompact (endChart.chart '' frontier container) :=
    hfrontierCompact.image_of_continuousOn (endChart.chart.continuousOn.mono hfrontierSource)
  obtain ⟨bound, hboundPositive, hbound⟩ := himageCompact.isBounded.exists_pos_norm_le
  obtain ⟨densityRadius, hdensityPositive, hdensity⟩ :=
    endChart.exists_radius_volumeDensity_bounds data hdecay
  let radius := max endChart.radius (max densityRadius bound)
  have hradius : endChart.radius ≤ radius := le_max_left _ _
  have hdensityRadius : densityRadius ≤ radius := le_trans (le_max_left _ _) (le_max_right _ _)
  have hboundRadius : bound ≤ radius := le_trans (le_max_right _ _) (le_max_right _ _)
  have htailVolume : data.volume (endChart.outerTail radius) = ⊤ :=
    endChart.outerTail_volume_eq_top data hradius
      (fun coordinate hcoordinate => (hdensity coordinate (lt_of_le_of_lt hdensityRadius hcoordinate)).1)
  have hdisjoint : Disjoint (endChart.outerTail radius) (frontier container) := by
    apply disjoint_left.mpr
    rintro point ⟨coordinate, hcoordinate, rfl⟩ hfrontier
    have htarget : coordinate ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact lt_of_le_of_lt hradius hcoordinate
    have hnorm := hbound (endChart.chart (endChart.chart.symm coordinate))
      ⟨endChart.chart.symm coordinate, hfrontier, rfl⟩
    rw [endChart.chart.right_inv htarget] at hnorm
    exact (not_lt_of_ge (hnorm.trans hboundRadius)) hcoordinate
  have houtside : endChart.outerTail radius ⊆ containerᶜ := by
    rcases preconnected_subset_or_compl_of_disjoint_frontier hclosed
      (endChart.outerTail_isPreconnected hradius) hdisjoint with hsubset | hsubset
    · have hmeasure := measure_mono (μ := data.volume) hsubset
      rw [htailVolume] at hmeasure
      exact False.elim ((not_le_of_gt (data.volume_compact_lt_top hcontainer)) hmeasure)
    · exact hsubset
  refine ⟨radius, lt_of_lt_of_le endChart.radius_pos hradius, ?_⟩
  intro coordinate hcoordinate hmember
  exact houtside ⟨coordinate, hcoordinate, rfl⟩ (interior_subset (hinside (Or.inr hmember)))

theorem inverse_tendsto_cocompact (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    Tendsto endChart.chart.symm (cocompact SpatialPoint) (cocompact M) := by
  apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
  intro compactSet hcompact
  obtain ⟨radius, _, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcompact
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop radius] with coordinate hcoordinate
  exact havoids coordinate hcoordinate

theorem coordinate_radius_bounded_on_compact (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    {compactSet : Set M} (hcompact : IsCompact compactSet) :
    ∃ radius > (0 : ℝ), ∀ point ∈ compactSet ∩ endChart.chart.source, ‖endChart.chart point‖ ≤ radius := by
  obtain ⟨radius, hradius, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcompact
  refine ⟨radius, hradius, ?_⟩
  intro point hpoint
  by_contra hbound
  have hnot := havoids (endChart.chart point) (lt_of_not_ge hbound)
  rw [endChart.chart.left_inv hpoint.2] at hnot
  exact hnot hpoint.1

end AsymptoticEnd

end

end JSPPenrose
