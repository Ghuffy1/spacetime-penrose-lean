module

public import JSPPenrose.ArtificialSphereCoordinates
public import JSPPenrose.CoordinateTruncationExhaustion

/-!
Geometry of sufficiently large coordinate truncations. A compact neighborhood
of the end's compact core lies in every sufficiently large truncation. The
closed truncation is then the closure of its interior, and its topological
frontier is exactly the artificial coordinate sphere. The physical manifold
boundary lies in the interior relative to the manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem mem_compl_outerTail_iff_norm_le (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius ≤ radius) {point : M}
    (hpoint : point ∈ endChart.chart.source) :
    point ∈ (endChart.outerTail radius)ᶜ ↔ ‖endChart.chart point‖ ≤ radius := by
  constructor
  · intro hmember
    apply le_of_not_gt
    intro hnorm
    exact hmember ⟨endChart.chart point, hnorm, endChart.chart.left_inv hpoint⟩
  · intro hnorm
    rintro ⟨coordinate, hcoordinate, hequal⟩
    have htarget : coordinate ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact hlarge.trans_lt hcoordinate
    have hgreater : radius < ‖endChart.chart point‖ := by
      rw [← hequal, endChart.chart.right_inv htarget]
      exact hcoordinate
    exact (not_lt_of_ge hnorm) hgreater

theorem chart_isImage_compl_outerTail (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius ≤ radius) :
    endChart.chart.IsImage (endChart.outerTail radius)ᶜ
      (closedBall (0 : SpatialPoint) radius) := by
  intro point hpoint
  simpa only [mem_closedBall, dist_zero_right] using
    (endChart.mem_compl_outerTail_iff_norm_le hlarge hpoint).symm

theorem mem_closure_interior_compl_outerTail_iff_norm_le
    (endChart : AsymptoticEnd M) {radius : ℝ}
    (hlarge : endChart.radius ≤ radius) {point : M}
    (hpoint : point ∈ endChart.chart.source) :
    point ∈ closure (interior (endChart.outerTail radius)ᶜ) ↔
      ‖endChart.chart point‖ ≤ radius := by
  have hradius : 0 < radius := endChart.radius_pos.trans_le hlarge
  have hclosure := (endChart.chart_isImage_compl_outerTail hlarge).interior.closure
  rw [interior_closedBall (0 : SpatialPoint) hradius.ne',
    closure_ball (0 : SpatialPoint) hradius.ne'] at hclosure
  simpa only [mem_closedBall, dist_zero_right] using (hclosure hpoint).symm

theorem mem_compl_outerTail_iff_interior_or_sphere
    (endChart : AsymptoticEnd M) {radius : ℝ}
    (hlarge : endChart.radius ≤ radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ)
    (point : M) :
    point ∈ (endChart.outerTail radius)ᶜ ↔
      point ∈ interior (endChart.outerTail radius)ᶜ ∨
        point ∈ endChart.chart.source ∧ ‖endChart.chart point‖ = radius := by
  classical
  have hradius : 0 < radius := endChart.radius_pos.trans_le hlarge
  constructor
  · intro hmember
    by_cases hinterior : point ∈ interior (endChart.outerTail radius)ᶜ
    · exact Or.inl hinterior
    · have hsource : point ∈ endChart.chart.source := by
        rw [endChart.chart_source]
        intro hcompact
        exact hinterior (hcore hcompact)
      have hnormLe := (endChart.mem_compl_outerTail_iff_norm_le hlarge hsource).mp hmember
      have hnormGe : radius ≤ ‖endChart.chart point‖ := by
        apply le_of_not_gt
        intro hnorm
        exact hinterior
          ((ArtificialSphereCoordinates.mem_truncation_iff_norm_lt
            endChart hradius hlarge hsource).mpr hnorm)
      exact Or.inr ⟨hsource, le_antisymm hnormLe hnormGe⟩
  · rintro (hinterior | ⟨hsource, hnorm⟩)
    · exact interior_subset hinterior
    · exact (endChart.mem_compl_outerTail_iff_norm_le hlarge hsource).mpr hnorm.le

theorem closure_interior_compl_outerTail (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius ≤ radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ) :
    closure (interior (endChart.outerTail radius)ᶜ) = (endChart.outerTail radius)ᶜ := by
  apply Subset.antisymm
  · exact (endChart.outerTail_isOpen hlarge).isClosed_compl.closure_interior_subset
  · intro point hpoint
    rcases (endChart.mem_compl_outerTail_iff_interior_or_sphere hlarge hcore point).mp
      hpoint with hinterior | ⟨hsource, hnorm⟩
    · exact subset_closure hinterior
    · exact (endChart.mem_closure_interior_compl_outerTail_iff_norm_le
        hlarge hsource).mpr hnorm.le

theorem frontier_compl_outerTail_eq_sphere (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius ≤ radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ) :
    frontier (endChart.outerTail radius)ᶜ =
      {point | point ∈ endChart.chart.source ∧ ‖endChart.chart point‖ = radius} := by
  have hradius : 0 < radius := endChart.radius_pos.trans_le hlarge
  rw [(endChart.outerTail_isOpen hlarge).isClosed_compl.frontier_eq]
  ext point
  constructor
  · rintro ⟨hmember, hnotInterior⟩
    rcases (endChart.mem_compl_outerTail_iff_interior_or_sphere hlarge hcore point).mp
      hmember with hinterior | hsphere
    · exact False.elim (hnotInterior hinterior)
    · exact hsphere
  · rintro ⟨hsource, hnorm⟩
    refine ⟨(endChart.mem_compl_outerTail_iff_norm_le hlarge hsource).mpr hnorm.le, ?_⟩
    intro hinterior
    have hlt := (ArtificialSphereCoordinates.mem_truncation_iff_norm_lt
      endChart hradius hlarge hsource).mp hinterior
    exact (not_lt_of_ge hnorm.ge) hlt

theorem exists_radius_core_subset_interior_compl_outerTail
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ cutoff > endChart.radius, ∀ radius : ℝ, cutoff ≤ radius →
      endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hinside, _⟩ :=
    exists_compact_between endChart.compactSet_isCompact isOpen_univ (subset_univ _)
  obtain ⟨bound, _hboundPositive, havoids⟩ :=
    endChart.exists_radius_avoiding_compact data hdecay hcontainer
  refine ⟨max endChart.radius bound + 1, ?_, ?_⟩
  · have hmaximum : endChart.radius ≤ max endChart.radius bound := le_max_left _ _
    linarith
  · intro radius hradius
    have hmaximum : bound ≤ max endChart.radius bound := le_max_right _ _
    have hbound : bound ≤ radius := by linarith
    apply hinside.trans
    apply interior_mono
    intro point hpoint
    rintro ⟨coordinate, hcoordinate, rfl⟩
    exact havoids coordinate (hbound.trans_lt hcoordinate) hpoint

theorem exists_radius_truncation_geometry (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ cutoff > endChart.radius, ∀ radius : ℝ, cutoff ≤ radius →
      endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ ∧
      (𝓡∂ 3).boundary M ⊆ interior (endChart.outerTail radius)ᶜ ∧
      closure (interior (endChart.outerTail radius)ᶜ) = (endChart.outerTail radius)ᶜ ∧
      frontier (endChart.outerTail radius)ᶜ =
        {point | point ∈ endChart.chart.source ∧ ‖endChart.chart point‖ = radius} := by
  obtain ⟨cutoff, hcutoff, hcore⟩ :=
    endChart.exists_radius_core_subset_interior_compl_outerTail data hdecay
  refine ⟨cutoff, hcutoff, ?_⟩
  intro radius hradius
  have hlarge : endChart.radius ≤ radius := hcutoff.le.trans hradius
  exact ⟨hcore radius hradius, endChart.boundary_subset.trans (hcore radius hradius),
    endChart.closure_interior_compl_outerTail hlarge (hcore radius hradius),
    endChart.frontier_compl_outerTail_eq_sphere hlarge (hcore radius hradius)⟩

theorem exists_regular_compact_coordinate_truncations [ConnectedSpace M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    ∃ radius : ℕ → ℝ, Tendsto radius atTop atTop ∧
      (∀ index, endChart.radius < radius index) ∧
      (∀ index, IsCompact (endChart.outerTail (radius index))ᶜ ∧
        endChart.compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ ∧
        (𝓡∂ 3).boundary M ⊆ interior (endChart.outerTail (radius index))ᶜ ∧
        closure (interior (endChart.outerTail (radius index))ᶜ) =
          (endChart.outerTail (radius index))ᶜ ∧
        frontier (endChart.outerTail (radius index))ᶜ =
          {point | point ∈ endChart.chart.source ∧ ‖endChart.chart point‖ = radius index}) ∧
      ∀ compactSet : Set M, IsCompact compactSet →
        ∀ᶠ index in atTop, compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ := by
  obtain ⟨cutoff, hcutoff, hgeometry⟩ :=
    endChart.exists_radius_truncation_geometry data hdecay
  let radius (index : ℕ) : ℝ := cutoff + index
  have hradius : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_left _ cutoff tendsto_natCast_atTop_atTop
  have hcutoffLe (index : ℕ) : cutoff ≤ radius index := by
    dsimp [radius]
    exact le_add_of_nonneg_right (Nat.cast_nonneg index)
  have hlarge (index : ℕ) : endChart.radius < radius index :=
    hcutoff.trans_le (hcutoffLe index)
  refine ⟨radius, hradius, hlarge, ?_, ?_⟩
  · intro index
    exact ⟨endChart.isCompact_compl_outerTail data hdecay hcore (hlarge index).le,
      hgeometry (radius index) (hcutoffLe index)⟩
  · intro compactSet hcompact
    exact endChart.eventually_compact_subset_interior_compl_outerTail
      data hdecay radius hradius hcompact

end

end JSPPenrose.AsymptoticEnd
