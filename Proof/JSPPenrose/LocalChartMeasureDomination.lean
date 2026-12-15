module

public import JSPPenrose.ChartLpTransfer
public import JSPPenrose.IntrinsicVolume

/-!
Two-sided intrinsic volume comparison becomes two finite measure
dominations for an actual chart neighborhood. Both coordinate maps are
made globally measurable by assigning a fixed value outside the relevant
chart domain. Restricting the measures keeps those assigned values out of
the change-of-variables identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance chartMeasureDominationMeasurableSpace : MeasurableSpace M := borel M
local instance chartMeasureDominationBorelSpace : BorelSpace M := ⟨rfl⟩

namespace SmoothInitialData

theorem exists_local_chart_measure_dominations (data : SmoothInitialData M) (center : M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      neighborhood ⊆ (extChartAt (𝓡∂ 3) center).source ∧
      ∃ forward inverse : ℝ≥0∞, forward ≠ ⊤ ∧ inverse ≠ ⊤ ∧
        ∃ coordinate : M → SpatialPoint, ∃ parametrization : SpatialPoint → M,
          Measurable coordinate ∧ Measurable parametrization ∧
          (∀ point ∈ neighborhood, coordinate point = extChartAt (𝓡∂ 3) center point) ∧
          (∀ point ∈ (extChartAt (𝓡∂ 3) center) '' neighborhood,
            parametrization point = (extChartAt (𝓡∂ 3) center).symm point) ∧
          Measure.map coordinate (Measure.restrict data.volume neighborhood) ≤
            inverse • Measure.restrict (MeasureTheory.volume : Measure SpatialPoint) ((extChartAt (𝓡∂ 3) center) '' neighborhood) ∧
          Measure.map parametrization
              (Measure.restrict (MeasureTheory.volume : Measure SpatialPoint) ((extChartAt (𝓡∂ 3) center) '' neighborhood)) ≤
            forward • Measure.restrict data.volume neighborhood := by
  classical
  obtain ⟨forward, _hforward, inverse, _hinverse, localRegion, hlocal, hsource, hcomparison⟩ :=
    data.local_volume_comparison center
  let neighborhood := interior localRegion
  have hopen : IsOpen neighborhood := isOpen_interior
  have hcenter : center ∈ neighborhood := mem_interior_iff_mem_nhds.mpr hlocal
  have hinside : neighborhood ⊆ (extChartAt (𝓡∂ 3) center).source := interior_subset.trans hsource
  let target := (extChartAt (𝓡∂ 3) center) '' neighborhood
  have htargetSubset : target ⊆ (extChartAt (𝓡∂ 3) center).target := by
    intro point hpoint
    change point ∈ (extChartAt (𝓡∂ 3) center) '' neighborhood at hpoint
    obtain ⟨original, horiginal, rfl⟩ := hpoint
    exact (extChartAt (𝓡∂ 3) center).map_source (hinside horiginal)
  have htargetMeasurable : MeasurableSet target := by
    have hequal : target = range (𝓡∂ 3) ∩
        (extChartAt (𝓡∂ 3) center).target ∩
          (extChartAt (𝓡∂ 3) center).symm ⁻¹' neighborhood := by
      ext point
      constructor
      · intro hpoint
        change point ∈ (extChartAt (𝓡∂ 3) center) '' neighborhood at hpoint
        obtain ⟨original, horiginal, rfl⟩ := hpoint
        have hinTarget := (extChartAt (𝓡∂ 3) center).map_source (hinside horiginal)
        refine ⟨⟨extChartAt_target_subset_range center hinTarget, hinTarget⟩, ?_⟩
        change (extChartAt (𝓡∂ 3) center).symm
          (extChartAt (𝓡∂ 3) center original) ∈ neighborhood
        rwa [(extChartAt (𝓡∂ 3) center).left_inv (hinside horiginal)]
      · rintro ⟨⟨_, hpoint⟩, hinversePoint⟩
        change (extChartAt (𝓡∂ 3) center).symm point ∈ neighborhood at hinversePoint
        change point ∈ (extChartAt (𝓡∂ 3) center) '' neighborhood
        exact ⟨(extChartAt (𝓡∂ 3) center).symm point, hinversePoint,
          (extChartAt (𝓡∂ 3) center).right_inv hpoint⟩
    have htargetOpen : IsOpen ((𝓡∂ 3).symm ⁻¹' (chartAt (EuclideanHalfSpace 3) center).target) :=
      (chartAt (EuclideanHalfSpace 3) center).open_target.preimage (𝓡∂ 3).continuous_symm
    have hpartial : MeasurableSet ((extChartAt (𝓡∂ 3) center).target) := by
      rw [extChartAt_target]
      exact htargetOpen.measurableSet.inter (𝓡∂ 3).isClosed_range.measurableSet
    have hpreimage : MeasurableSet ((extChartAt (𝓡∂ 3) center).target ∩
        (extChartAt (𝓡∂ 3) center).symm ⁻¹' neighborhood) := by
      let measurableInverse : SpatialPoint → M :=
        ((extChartAt (𝓡∂ 3) center).target).piecewise
          (extChartAt (𝓡∂ 3) center).symm (fun _ => center)
      have hmeasurableInverse : Measurable measurableInverse :=
        (continuousOn_extChartAt_symm center).measurable_piecewise continuousOn_const hpartial
      have heq : (extChartAt (𝓡∂ 3) center).target ∩
          (extChartAt (𝓡∂ 3) center).symm ⁻¹' neighborhood =
          (extChartAt (𝓡∂ 3) center).target ∩ measurableInverse ⁻¹' neighborhood := by
        ext point
        constructor <;> rintro ⟨hpoint, hvalue⟩
        · refine ⟨hpoint, ?_⟩
          change measurableInverse point ∈ neighborhood
          change (extChartAt (𝓡∂ 3) center).symm point ∈ neighborhood at hvalue
          rw [show measurableInverse point = (extChartAt (𝓡∂ 3) center).symm point from
            piecewise_eq_of_mem _ _ _ hpoint]
          exact hvalue
        · refine ⟨hpoint, ?_⟩
          change (extChartAt (𝓡∂ 3) center).symm point ∈ neighborhood
          change measurableInverse point ∈ neighborhood at hvalue
          rw [show measurableInverse point = (extChartAt (𝓡∂ 3) center).symm point from
            piecewise_eq_of_mem _ _ _ hpoint] at hvalue
          exact hvalue
      rw [heq]
      exact hpartial.inter (hmeasurableInverse hopen.measurableSet)
    rw [hequal]
    simpa only [inter_assoc] using (𝓡∂ 3).isClosed_range.measurableSet.inter hpreimage
  let coordinate : M → SpatialPoint :=
    neighborhood.piecewise (extChartAt (𝓡∂ 3) center) (fun _ => 0)
  let parametrization : SpatialPoint → M :=
    target.piecewise (extChartAt (𝓡∂ 3) center).symm (fun _ => center)
  have hcoordinate : Measurable coordinate :=
    ((continuousOn_extChartAt center).mono hinside).measurable_piecewise
      continuousOn_const hopen.measurableSet
  have hparametrization : Measurable parametrization :=
    ((continuousOn_extChartAt_symm center).mono htargetSubset).measurable_piecewise
      continuousOn_const htargetMeasurable
  refine ⟨neighborhood, hopen, hcenter, hinside,
    (forward : ℝ≥0∞) ^ (3 : ℝ), (inverse : ℝ≥0∞) ^ (3 : ℝ), by finiteness, by finiteness,
    coordinate, parametrization, hcoordinate, hparametrization,
    (fun _ hp => piecewise_eq_of_mem _ _ _ hp),
    (fun _ hp => piecewise_eq_of_mem _ _ _ hp), ?_, ?_⟩
  · apply Measure.le_iff.mpr
    intro measurable hmeasurable
    rw [Measure.map_apply hcoordinate hmeasurable,
      Measure.restrict_apply (hcoordinate hmeasurable), smul_apply,
      Measure.restrict_apply hmeasurable]
    let selected := coordinate ⁻¹' measurable ∩ neighborhood
    have hselected : selected ⊆ localRegion := inter_subset_right.trans interior_subset
    have himage : (extChartAt (𝓡∂ 3) center) '' selected = measurable ∩ target := by
      ext point
      constructor
      · rintro ⟨original, horiginal, rfl⟩
        change coordinate original ∈ measurable ∧ original ∈ neighborhood at horiginal
        refine ⟨?_, original, horiginal.2, rfl⟩
        have hvalue := horiginal.1
        rw [show coordinate original = extChartAt (𝓡∂ 3) center original from
          piecewise_eq_of_mem _ _ _ horiginal.2] at hvalue
        exact hvalue
      · rintro ⟨hpoint, htargetPoint⟩
        change point ∈ (extChartAt (𝓡∂ 3) center) '' neighborhood at htargetPoint
        obtain ⟨original, horiginal, rfl⟩ := htargetPoint
        refine ⟨original, ?_, rfl⟩
        change coordinate original ∈ measurable ∧ original ∈ neighborhood
        refine ⟨?_, horiginal⟩
        rw [show coordinate original = extChartAt (𝓡∂ 3) center original from
          piecewise_eq_of_mem _ _ _ horiginal]
        exact hpoint
    simpa only [himage, selected, target, smul_eq_mul] using
      (hcomparison selected hselected).2
  · apply Measure.le_iff.mpr
    intro measurable hmeasurable
    rw [Measure.map_apply hparametrization hmeasurable,
      Measure.restrict_apply (hparametrization hmeasurable), smul_apply,
      Measure.restrict_apply hmeasurable]
    have hselected : measurable ∩ neighborhood ⊆ localRegion := inter_subset_right.trans interior_subset
    have hequal : parametrization ⁻¹' measurable ∩ target =
        (extChartAt (𝓡∂ 3) center) '' (measurable ∩ neighborhood) := by
      ext point
      constructor
      · rintro ⟨hvalue, htargetPoint⟩
        change point ∈ (extChartAt (𝓡∂ 3) center) '' neighborhood at htargetPoint
        obtain ⟨original, horiginal, rfl⟩ := htargetPoint
        refine ⟨original, ⟨?_, horiginal⟩, rfl⟩
        change parametrization (extChartAt (𝓡∂ 3) center original) ∈ measurable at hvalue
        rw [show parametrization (extChartAt (𝓡∂ 3) center original) =
          (extChartAt (𝓡∂ 3) center).symm (extChartAt (𝓡∂ 3) center original) from
            piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ horiginal),
          (extChartAt (𝓡∂ 3) center).left_inv (hinside horiginal)] at hvalue
        exact hvalue
      · rintro ⟨original, ⟨hmeasurablePoint, horiginal⟩, rfl⟩
        refine ⟨?_, original, horiginal, rfl⟩
        change parametrization (extChartAt (𝓡∂ 3) center original) ∈ measurable
        rw [show parametrization (extChartAt (𝓡∂ 3) center original) =
          (extChartAt (𝓡∂ 3) center).symm (extChartAt (𝓡∂ 3) center original) from
            piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ horiginal),
          (extChartAt (𝓡∂ 3) center).left_inv (hinside horiginal)]
        exact hmeasurablePoint
    rw [hequal]
    exact (hcomparison (measurable ∩ neighborhood) hselected).1

end SmoothInitialData

end

end JSPPenrose
