module

public import JSPPenrose.EndCompactification
public import JSPPenrose.CompactCoordinateCover

/-!
Coordinate truncations eventually contain every compact subset in their
interiors. This gives both pointwise exhaustion and eventual containment of
the compact coordinate regions used in local scalar estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem outerTail_antitone (endChart : AsymptoticEnd M) : Antitone endChart.outerTail := by
  intro first second hle
  rintro point ⟨coordinate, hcoordinate, rfl⟩
  exact ⟨coordinate, hle.trans_lt hcoordinate, rfl⟩

variable [T2Space M]

theorem eventually_compact_subset_interior_compl_outerTail (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (radius : ℕ → ℝ) (hradius : Tendsto radius atTop atTop)
    {compactSet : Set M} (hcompact : IsCompact compactSet) :
    ∀ᶠ index in atTop, compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hinside, _⟩ :=
    exists_compact_between hcompact isOpen_univ (subset_univ _)
  obtain ⟨cutoff, _, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcontainer
  filter_upwards [hradius.eventually_ge_atTop cutoff] with index hindex
  apply hinside.trans
  apply interior_mono
  intro point hpoint
  rintro ⟨coordinate, hcoordinate, rfl⟩
  exact havoids coordinate (hindex.trans_lt hcoordinate) hpoint

theorem eventually_mem_interior_compl_outerTail (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (radius : ℕ → ℝ) (hradius : Tendsto radius atTop atTop) (point : M) :
    ∀ᶠ index in atTop, point ∈ interior (endChart.outerTail (radius index))ᶜ := by
  filter_upwards [endChart.eventually_compact_subset_interior_compl_outerTail data hdecay
    radius hradius (isCompact_singleton (x := point))] with index hindex
  exact hindex (mem_singleton point)

theorem eventually_coordinate_region_subset_interior_compl_outerTail
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (radius : ℕ → ℝ)
    (hradius : Tendsto radius atTop atTop) (center : M) (region : Set SpatialPoint)
    (hcompact : IsCompact region)
    (htarget : region ⊆ (extChartAt (𝓡∂ 3) center).target) :
    ∀ᶠ index in atTop, ∀ coordinate ∈ region,
      (extChartAt (𝓡∂ 3) center).symm coordinate ∈
        interior (endChart.outerTail (radius index))ᶜ := by
  have himage : IsCompact ((extChartAt (𝓡∂ 3) center).symm '' region) :=
    hcompact.image_of_continuousOn ((continuousOn_extChartAt_symm center).mono htarget)
  filter_upwards [endChart.eventually_compact_subset_interior_compl_outerTail data hdecay
    radius hradius himage] with index hindex coordinate hcoordinate
  exact hindex ⟨coordinate, hcoordinate, rfl⟩

theorem exists_compact_coordinate_truncations [ConnectedSpace M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    ∃ radius : ℕ → ℝ, Tendsto radius atTop atTop ∧
      (∀ index, endChart.radius ≤ radius index) ∧
      (∀ index, IsCompact (endChart.outerTail (radius index))ᶜ) ∧
      ∀ compactSet : Set M, IsCompact compactSet →
        ∀ᶠ index in atTop, compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ := by
  let radius (index : ℕ) : ℝ := endChart.radius + index
  have hradius : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_left _ endChart.radius tendsto_natCast_atTop_atTop
  have hlarge (index : ℕ) : endChart.radius ≤ radius index := by
    dsimp [radius]
    exact le_add_of_nonneg_right (Nat.cast_nonneg index)
  exact ⟨radius, hradius, hlarge,
    fun index => endChart.isCompact_compl_outerTail data hdecay hcore (hlarge index),
    fun _ hcompact => endChart.eventually_compact_subset_interior_compl_outerTail
      data hdecay radius hradius hcompact⟩

end

end JSPPenrose.AsymptoticEnd
