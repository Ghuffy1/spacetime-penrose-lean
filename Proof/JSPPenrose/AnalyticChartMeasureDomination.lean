module

public import JSPPenrose.BoundaryChartVolumeComparison
public import JSPPenrose.ChartLpTransfer

/-!
Restricted analytic chart coordinates have globally measurable
representatives. Two-sided set-volume comparison therefore gives the
two measure dominations used by the L2 pullback operators. The boundary
corollary supplies all comparison hypotheses from the actual metric and
the fixed smooth shear.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance analyticChartDominationMeasurableSpace : MeasurableSpace M := borel M
local instance analyticChartDominationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem ScalarAnalyticCoordinates.exists_restricted_measure_dominations
    (patch : ScalarAnalyticCoordinates M) (data : SmoothInitialData M)
    (htarget : MeasurableSet patch.target)
    (neighborhood : Set M) (hopen : IsOpen neighborhood)
    (hsubset : neighborhood ⊆ patch.domain)
    (forward reverse : ℝ≥0∞) (_hforward : forward ≠ ⊤) (_hreverse : reverse ≠ ⊤)
    (hcomparison : ∀ region ⊆ neighborhood,
      MeasureTheory.volume (patch.coordinate '' region) ≤ forward * data.volume region ∧
      data.volume region ≤ reverse * MeasureTheory.volume (patch.coordinate '' region)) :
    ∃ coordinate : M → SpatialPoint, ∃ parametrization : SpatialPoint → M,
      Measurable coordinate ∧ Measurable parametrization ∧
      (∀ point ∈ neighborhood, coordinate point = patch.coordinate point) ∧
      (∀ point ∈ patch.coordinate '' neighborhood,
        parametrization point = patch.parametrization point) ∧
      Measure.map coordinate (Measure.restrict data.volume neighborhood) ≤
        reverse • Measure.restrict (MeasureTheory.volume : Measure SpatialPoint)
          (patch.coordinate '' neighborhood) ∧
      Measure.map parametrization
          (Measure.restrict (MeasureTheory.volume : Measure SpatialPoint)
            (patch.coordinate '' neighborhood)) ≤
        forward • Measure.restrict data.volume neighborhood := by
  classical
  let target := patch.coordinate '' neighborhood
  have htargetSubset : target ⊆ patch.target := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact patch.coordinate_mapsTo (hsubset hpoint)
  let wholeParametrization : SpatialPoint → M :=
    patch.target.piecewise patch.parametrization (fun _ => patch.center)
  have hwholeParametrization : Measurable wholeParametrization :=
    patch.parametrization_smooth.continuousOn.measurable_piecewise continuousOn_const htarget
  have htargetEqual : target = patch.target ∩ wholeParametrization ⁻¹' neighborhood := by
    ext point
    constructor
    · rintro ⟨original, horiginal, rfl⟩
      have hcoordinate := patch.coordinate_mapsTo (hsubset horiginal)
      refine ⟨hcoordinate, ?_⟩
      change wholeParametrization (patch.coordinate original) ∈ neighborhood
      rw [show wholeParametrization (patch.coordinate original) =
          patch.parametrization (patch.coordinate original) from
        piecewise_eq_of_mem _ _ _ hcoordinate,
        patch.parametrization_coordinate original (hsubset horiginal)]
      exact horiginal
    · rintro ⟨hpoint, hparametrization⟩
      have hpreimage : patch.parametrization point ∈ neighborhood := by
        change wholeParametrization point ∈ neighborhood at hparametrization
        rwa [show wholeParametrization point = patch.parametrization point from
          piecewise_eq_of_mem _ _ _ hpoint] at hparametrization
      exact ⟨patch.parametrization point, hpreimage, patch.coordinate_parametrization point hpoint⟩
  have htargetMeasurable : MeasurableSet target := by
    rw [htargetEqual]
    exact htarget.inter (hwholeParametrization hopen.measurableSet)
  let coordinate : M → SpatialPoint :=
    neighborhood.piecewise patch.coordinate (fun _ => 0)
  let parametrization : SpatialPoint → M :=
    target.piecewise patch.parametrization (fun _ => patch.center)
  have hcoordinate : Measurable coordinate :=
    ((patch.coordinate_smooth.mono hsubset).continuousOn).measurable_piecewise
      continuousOn_const hopen.measurableSet
  have hparametrization : Measurable parametrization :=
    ((patch.parametrization_smooth.mono htargetSubset).continuousOn).measurable_piecewise
      continuousOn_const htargetMeasurable
  refine ⟨coordinate, parametrization, hcoordinate, hparametrization,
    (fun _ hpoint => piecewise_eq_of_mem _ _ _ hpoint),
    (fun _ hpoint => piecewise_eq_of_mem _ _ _ hpoint), ?_, ?_⟩
  · apply Measure.le_iff.mpr
    intro measurable hmeasurable
    rw [Measure.map_apply hcoordinate hmeasurable,
      Measure.restrict_apply (hcoordinate hmeasurable), smul_apply,
      Measure.restrict_apply hmeasurable]
    let selected := coordinate ⁻¹' measurable ∩ neighborhood
    have hselected : selected ⊆ neighborhood := inter_subset_right
    have himage : patch.coordinate '' selected = measurable ∩ target := by
      ext point
      constructor
      · rintro ⟨original, horiginal, rfl⟩
        change coordinate original ∈ measurable ∧ original ∈ neighborhood at horiginal
        refine ⟨?_, original, horiginal.2, rfl⟩
        have hvalue := horiginal.1
        rwa [show coordinate original = patch.coordinate original from
          piecewise_eq_of_mem _ _ _ horiginal.2] at hvalue
      · rintro ⟨hpoint, htargetPoint⟩
        change point ∈ patch.coordinate '' neighborhood at htargetPoint
        obtain ⟨original, horiginal, rfl⟩ := htargetPoint
        refine ⟨original, ?_, rfl⟩
        change coordinate original ∈ measurable ∧ original ∈ neighborhood
        refine ⟨?_, horiginal⟩
        rw [show coordinate original = patch.coordinate original from
          piecewise_eq_of_mem _ _ _ horiginal]
        exact hpoint
    simpa only [himage, selected, target, smul_eq_mul] using
      (hcomparison selected hselected).2
  · apply Measure.le_iff.mpr
    intro measurable hmeasurable
    rw [Measure.map_apply hparametrization hmeasurable,
      Measure.restrict_apply (hparametrization hmeasurable), smul_apply,
      Measure.restrict_apply hmeasurable]
    have hequal : parametrization ⁻¹' measurable ∩ target =
        patch.coordinate '' (measurable ∩ neighborhood) := by
      ext point
      constructor
      · rintro ⟨hvalue, htargetPoint⟩
        change point ∈ patch.coordinate '' neighborhood at htargetPoint
        obtain ⟨original, horiginal, rfl⟩ := htargetPoint
        refine ⟨original, ⟨?_, horiginal⟩, rfl⟩
        change parametrization (patch.coordinate original) ∈ measurable at hvalue
        rwa [show parametrization (patch.coordinate original) =
            patch.parametrization (patch.coordinate original) from
          piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ horiginal),
          patch.parametrization_coordinate original (hsubset horiginal)] at hvalue
      · rintro ⟨original, ⟨hmeasurablePoint, horiginal⟩, rfl⟩
        refine ⟨?_, original, horiginal, rfl⟩
        change parametrization (patch.coordinate original) ∈ measurable
        rw [show parametrization (patch.coordinate original) =
            patch.parametrization (patch.coordinate original) from
          piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ horiginal),
          patch.parametrization_coordinate original (hsubset horiginal)]
        exact hmeasurablePoint
    rw [hequal]
    exact (hcomparison (measurable ∩ neighborhood) inter_subset_right).1

theorem BoundaryScalarPatch.exists_local_measure_dominations
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ patch.center.val ∈ neighborhood ∧
      neighborhood ⊆ patch.coordinates.domain ∧
      ∃ forward reverse : ℝ≥0∞, forward ≠ ⊤ ∧ reverse ≠ ⊤ ∧
        ∃ coordinate : M → SpatialPoint, ∃ parametrization : SpatialPoint → M,
          Measurable coordinate ∧ Measurable parametrization ∧
          (∀ point ∈ neighborhood, coordinate point = patch.coordinates.coordinate point) ∧
          (∀ point ∈ patch.coordinates.coordinate '' neighborhood,
            parametrization point = patch.coordinates.parametrization point) ∧
          Measure.map coordinate (Measure.restrict data.volume neighborhood) ≤
            reverse • Measure.restrict (MeasureTheory.volume : Measure SpatialPoint)
              (patch.coordinates.coordinate '' neighborhood) ∧
          Measure.map parametrization
              (Measure.restrict (MeasureTheory.volume : Measure SpatialPoint)
                (patch.coordinates.coordinate '' neighborhood)) ≤
            forward • Measure.restrict data.volume neighborhood := by
  obtain ⟨neighborhood, hopen, hcenter, hsubset, forward, reverse,
      hforward, hreverse, hcomparison⟩ := patch.exists_local_volume_comparison
  have htarget : MeasurableSet patch.coordinates.target :=
    ((Metric.isClosed_closedBall : IsClosed (Metric.closedBall patch.base patch.radius)).inter
      (𝓡∂ 3).isClosed_range).measurableSet
  obtain ⟨coordinate, parametrization, hcoordinate, hparametrization, hcoordinateEqual,
      hparametrizationEqual, hforwardMap, hreverseMap⟩ :=
    patch.coordinates.exists_restricted_measure_dominations data htarget neighborhood hopen hsubset
      forward reverse hforward hreverse hcomparison
  exact ⟨neighborhood, hopen, hcenter, hsubset, forward, reverse, hforward, hreverse,
    coordinate, parametrization, hcoordinate, hparametrization, hcoordinateEqual,
    hparametrizationEqual, hforwardMap, hreverseMap⟩

end

end JSPPenrose
