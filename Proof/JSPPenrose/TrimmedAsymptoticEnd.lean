module

public import JSPPenrose.EndCompactification
public import JSPPenrose.CompactModificationCharges

/-!
Enlarging the compact core of an asymptotic end leaves its coordinate
functions, differentiated decay and ADM charges unchanged.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def trimmedChart (endChart : AsymptoticEnd M) (radius : ℝ) :
    OpenPartialHomeomorph M SpatialPoint :=
  (endChart.chart.symm.restrOpen {point | radius < ‖point‖}
    (isOpen_lt continuous_const continuous_norm)).symm

theorem trimmedChart_apply (endChart : AsymptoticEnd M) (radius : ℝ) (point : M) :
    trimmedChart endChart radius point = endChart.chart point := rfl

theorem trimmedChart_symm_apply (endChart : AsymptoticEnd M) (radius : ℝ)
    (point : SpatialPoint) : (trimmedChart endChart radius).symm point = endChart.chart.symm point := rfl

theorem trimmedChart_source (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius ≤ radius) :
    (trimmedChart endChart radius).source = endChart.outerTail radius := by
  change (endChart.chart.source ∩ endChart.chart ⁻¹' {point | radius < ‖point‖}) =
    endChart.outerTail radius
  ext point
  constructor
  · rintro ⟨hsource, hlarge⟩
    exact ⟨endChart.chart point, hlarge, endChart.chart.left_inv hsource⟩
  · rintro ⟨coordinate, hcoordinate, rfl⟩
    have htarget : coordinate ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact lt_of_le_of_lt hradius hcoordinate
    exact ⟨endChart.chart.map_target htarget, by
      change radius < ‖endChart.chart (endChart.chart.symm coordinate)‖
      rwa [endChart.chart.right_inv htarget]⟩

theorem trimmedChart_target (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius ≤ radius) :
    (trimmedChart endChart radius).target = {point | radius < ‖point‖} := by
  change endChart.chart.target ∩ {point | radius < ‖point‖} = {point | radius < ‖point‖}
  apply inter_eq_right.mpr
  intro point hpoint
  rw [endChart.chart_target]
  exact lt_of_le_of_lt hradius hpoint

def trim (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius ≤ radius) (hcompact : IsCompact (endChart.outerTail radius)ᶜ) :
    AsymptoticEnd M where
  compactSet := (endChart.outerTail radius)ᶜ
  compactSet_isCompact := hcompact
  boundary_subset := by
    intro point hboundary htail
    have hsource := endChart.outerTail_subset_source hradius htail
    rw [endChart.chart_source] at hsource
    exact hsource (endChart.boundary_subset hboundary)
  radius := radius
  radius_pos := lt_of_lt_of_le endChart.radius_pos hradius
  chart := trimmedChart endChart radius
  chart_source := by rw [trimmedChart_source endChart radius hradius, compl_compl]
  chart_target := trimmedChart_target endChart radius hradius
  chart_smooth := by
    change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ endChart.chart
      (trimmedChart endChart radius).source
    rw [trimmedChart_source endChart radius hradius]
    exact endChart.chart_smooth.mono (endChart.outerTail_subset_source hradius)
  inverse_smooth := by
    change ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ endChart.chart.symm
      (trimmedChart endChart radius).target
    rw [trimmedChart_target endChart radius hradius]
    apply endChart.inverse_smooth.mono
    intro point hpoint
    rw [endChart.chart_target]
    exact lt_of_le_of_lt hradius hpoint

theorem trim_coordinate_fields (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius ≤ radius) (hcompact : IsCompact (endChart.outerTail radius)ᶜ)
    (data : SmoothInitialData M) :
    (endChart.trim radius hradius hcompact).metricInCoordinates data = endChart.metricInCoordinates data ∧
      (endChart.trim radius hradius hcompact).tensorInCoordinates data = endChart.tensorInCoordinates data :=
  ⟨rfl, rfl⟩

theorem trim_hasRequiredDecay (endChart : AsymptoticEnd M) (radius : ℝ)
    (hradius : endChart.radius ≤ radius) (hcompact : IsCompact (endChart.outerTail radius)ᶜ)
    (data : SmoothInitialData M) :
    (endChart.trim radius hradius hcompact).HasRequiredDecay data ↔ endChart.HasRequiredDecay data :=
  Iff.rfl

theorem exists_trim_avoiding_compact [ConnectedSpace M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    {compact : Set M} (hcompact : IsCompact compact) :
    ∃ radius, ∃ hradius : endChart.radius ≤ radius,
      ∃ htailCompact : IsCompact (endChart.outerTail radius)ᶜ,
        compact ⊆ (endChart.trim radius hradius htailCompact).compactSet := by
  obtain ⟨avoidRadius, _hpositive, havoid⟩ :=
    endChart.exists_radius_avoiding_compact data hdecay hcompact
  let radius := max endChart.radius avoidRadius
  have hradius : endChart.radius ≤ radius := le_max_left _ _
  have htailCompact := endChart.isCompact_compl_outerTail data hdecay hcore hradius
  refine ⟨radius, hradius, htailCompact, ?_⟩
  intro point hpoint htail
  obtain ⟨coordinate, hcoordinate, rfl⟩ := htail
  exact havoid coordinate (lt_of_le_of_lt (le_max_right _ _) hcoordinate) hpoint

end

end JSPPenrose.AsymptoticEnd
