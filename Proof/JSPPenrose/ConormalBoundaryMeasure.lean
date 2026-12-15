module

public import JSPPenrose.ChartVolumeComparison
public import JSPPenrose.ConormalBoundaryCoordinates
public import JSPPenrose.AnalyticChartMeasureDomination
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Supplied smooth boundary shears have two-sided local volume comparison
and actual measurable coordinate representatives. The constants come
from the original metric and the chosen shear and inverse.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance conormalChartVolumeMeasurableSpace : MeasurableSpace M := borel M
local instance conormalChartVolumeBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_local_volume_comparison (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ patch.center.val ∈ neighborhood ∧
      neighborhood ⊆ patch.coordinates.domain ∧
      ∃ forward reverse : ℝ≥0∞, forward ≠ ⊤ ∧ reverse ≠ ⊤ ∧
        ∀ region ⊆ neighborhood,
          MeasureTheory.volume (patch.coordinates.coordinate '' region) ≤ forward * data.volume region ∧
          data.volume region ≤ reverse * MeasureTheory.volume (patch.coordinates.coordinate '' region) := by
  obtain ⟨chartForward, _hchartForward, chartReverse, _hchartReverse,
      chartRegion, hchartRegion, _hchartSource, hchartCompare⟩ :=
    data.local_volume_comparison patch.center.val
  have hforwardAt : ContDiffAt ℝ 1 patch.change patch.base :=
    (patch.forward_smooth.contDiffAt (patch.change.open_source.mem_nhds patch.base_mem_source)).of_le
      (by norm_num)
  have hinverseAt : ContDiffAt ℝ 1 patch.change.symm patch.base :=
    (patch.inverse_smooth.contDiffAt (patch.change.open_target.mem_nhds patch.base_mem_target)).of_le
      (by norm_num)
  obtain ⟨shearForward, forwardRegion, hforwardRegion, hforwardLip⟩ :=
    hforwardAt.exists_lipschitzOnWith
  obtain ⟨shearReverse, reverseRegion, hreverseRegion, hreverseLip⟩ :=
    hinverseAt.exists_lipschitzOnWith
  have hcoordinateCenter : patch.coordinates.coordinate patch.center.val = patch.base := by
    change patch.change.symm patch.base = patch.base
    exact patch.inverse_base
  have hcoordinateContinuous : ContinuousAt patch.coordinates.coordinate patch.center.val :=
    patch.coordinates.coordinate_smooth.continuousOn.continuousAt
      (patch.coordinates.domain_open.mem_nhds patch.coordinates.center_mem_domain)
  have hextChartContinuous : ContinuousAt (extChartAt (𝓡∂ 3) patch.center.val) patch.center.val :=
    (continuousOn_extChartAt patch.center.val).continuousAt
      (extChartAt_source_mem_nhds (I := 𝓡∂ 3) patch.center.val)
  have hpreForward : patch.coordinates.coordinate ⁻¹' forwardRegion ∈ 𝓝 patch.center.val :=
    hcoordinateContinuous.preimage_mem_nhds (by simpa only [hcoordinateCenter] using hforwardRegion)
  have hpreReverse : (extChartAt (𝓡∂ 3) patch.center.val) ⁻¹' reverseRegion ∈ 𝓝 patch.center.val :=
    hextChartContinuous.preimage_mem_nhds hreverseRegion
  let selected := chartRegion ∩ patch.coordinates.domain ∩
    patch.coordinates.coordinate ⁻¹' forwardRegion ∩
      (extChartAt (𝓡∂ 3) patch.center.val) ⁻¹' reverseRegion
  have hselected : selected ∈ 𝓝 patch.center.val :=
    inter_mem (inter_mem (inter_mem hchartRegion
      (patch.coordinates.domain_open.mem_nhds patch.coordinates.center_mem_domain))
      hpreForward) hpreReverse
  let neighborhood := interior selected
  have hinside : neighborhood ⊆ selected := interior_subset
  refine ⟨neighborhood, isOpen_interior, mem_interior_iff_mem_nhds.mpr hselected,
    (fun _ hpoint => (hinside hpoint).1.1.2),
    (shearReverse : ℝ≥0∞) ^ (3 : ℝ) * (chartForward : ℝ≥0∞) ^ (3 : ℝ),
    (chartReverse : ℝ≥0∞) ^ (3 : ℝ) * (shearForward : ℝ≥0∞) ^ (3 : ℝ),
    by finiteness, by finiteness, ?_⟩
  intro region hregion
  have hregionSelected : region ⊆ selected := hregion.trans hinside
  have hregionChart : region ⊆ chartRegion := fun _ hpoint => (hregionSelected hpoint).1.1.1
  have hregionDomain : region ⊆ patch.coordinates.domain := fun _ hpoint =>
    (hregionSelected hpoint).1.1.2
  have hextReverse : (extChartAt (𝓡∂ 3) patch.center.val) '' region ⊆ reverseRegion := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hregionSelected hpoint).2
  have hcoordinateForward : patch.coordinates.coordinate '' region ⊆ forwardRegion := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hregionSelected hpoint).1.2
  have hcoordinateImage : patch.change.symm ''
      ((extChartAt (𝓡∂ 3) patch.center.val) '' region) =
        patch.coordinates.coordinate '' region := by
    change patch.change.symm '' ((extChartAt (𝓡∂ 3) patch.center.val) '' region) =
      (patch.change.symm ∘ extChartAt (𝓡∂ 3) patch.center.val) '' region
    exact image_image _ _ _
  have hextImage : patch.change '' (patch.coordinates.coordinate '' region) =
      (extChartAt (𝓡∂ 3) patch.center.val) '' region := by
    ext coordinate
    constructor
    · rintro ⟨_, ⟨point, hpoint, rfl⟩, rfl⟩
      refine ⟨point, hpoint, ?_⟩
      change extChartAt (𝓡∂ 3) patch.center.val point =
        patch.change (patch.change.symm (extChartAt (𝓡∂ 3) patch.center.val point))
      exact (patch.change.right_inv (hregionDomain hpoint).2.1).symm
    · rintro ⟨point, hpoint, rfl⟩
      refine ⟨patch.coordinates.coordinate point, mem_image_of_mem _ hpoint, ?_⟩
      exact patch.change.right_inv (hregionDomain hpoint).2.1
  have hreverseMeasure := GeometricMeasure.lipschitzOn_image_le 3
    (hreverseLip.mono hextReverse)
  have hforwardMeasure := GeometricMeasure.lipschitzOn_image_le 3
    (hforwardLip.mono hcoordinateForward)
  have hreverseMeasure' : MeasureTheory.volume (patch.coordinates.coordinate '' region) ≤
      (shearReverse : ℝ≥0∞) ^ (3 : ℝ) *
        MeasureTheory.volume ((extChartAt (𝓡∂ 3) patch.center.val) '' region) := by
    simpa only [GeometricMeasure.euclidean_eq_volume, Nat.cast_ofNat, hcoordinateImage]
      using hreverseMeasure
  have hforwardMeasure' :
      MeasureTheory.volume ((extChartAt (𝓡∂ 3) patch.center.val) '' region) ≤
        (shearForward : ℝ≥0∞) ^ (3 : ℝ) *
          MeasureTheory.volume (patch.coordinates.coordinate '' region) := by
    simpa only [GeometricMeasure.euclidean_eq_volume, Nat.cast_ofNat, hextImage]
      using hforwardMeasure
  constructor
  · calc
      MeasureTheory.volume (patch.coordinates.coordinate '' region) ≤
          (shearReverse : ℝ≥0∞) ^ (3 : ℝ) *
            MeasureTheory.volume ((extChartAt (𝓡∂ 3) patch.center.val) '' region) :=
        hreverseMeasure'
      _ ≤ (shearReverse : ℝ≥0∞) ^ (3 : ℝ) *
          ((chartForward : ℝ≥0∞) ^ (3 : ℝ) * data.volume region) := by
        gcongr
        exact (hchartCompare region hregionChart).1
      _ = ((shearReverse : ℝ≥0∞) ^ (3 : ℝ) * (chartForward : ℝ≥0∞) ^ (3 : ℝ)) *
          data.volume region := (mul_assoc _ _ _).symm
  · calc
      data.volume region ≤ (chartReverse : ℝ≥0∞) ^ (3 : ℝ) *
          MeasureTheory.volume ((extChartAt (𝓡∂ 3) patch.center.val) '' region) :=
        (hchartCompare region hregionChart).2
      _ ≤ (chartReverse : ℝ≥0∞) ^ (3 : ℝ) *
          ((shearForward : ℝ≥0∞) ^ (3 : ℝ) *
            MeasureTheory.volume (patch.coordinates.coordinate '' region)) := by
        gcongr
      _ = ((chartReverse : ℝ≥0∞) ^ (3 : ℝ) * (shearForward : ℝ≥0∞) ^ (3 : ℝ)) *
          MeasureTheory.volume (patch.coordinates.coordinate '' region) := (mul_assoc _ _ _).symm

theorem exists_local_measure_dominations (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) :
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
    hforward, hreverse, hcomparison⟩ := patch.exists_local_volume_comparison data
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

end JSPPenrose.ConormalBoundaryPatch
