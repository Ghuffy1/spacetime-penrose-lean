module

public import JSPPenrose.SurfaceScalarIntegration
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The actual induced surface area measure is positive on every nonempty
open set, by its proved positive coordinate density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance surfaceAreaPositivityAmbientMeasurableSpace : MeasurableSpace M := borel M
local instance surfaceAreaPositivityAmbientBorelSpace : BorelSpace M := ⟨rfl⟩
local instance surfaceAreaPositivitySurfaceMeasurableSpace : MeasurableSpace S := borel S
local instance surfaceAreaPositivitySurfaceBorelSpace : BorelSpace S := ⟨rfl⟩

theorem inducedAreaMeasure_isOpenPosMeasure (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) :
    Measure.IsOpenPosMeasure (surface.inducedAreaMeasure data) := by
  constructor
  intro region hopen hnonempty
  obtain ⟨center, hcenter⟩ := hnonempty
  let chart := chartAt SurfacePoint center
  let patch := region ∩ chart.source
  let coordinatePatch := chart '' patch
  have hpatchOpen : IsOpen patch := hopen.inter chart.open_source
  have hcenterPatch : center ∈ patch := ⟨hcenter, mem_chart_source SurfacePoint center⟩
  have hcoordinateOpen : IsOpen coordinatePatch :=
    chart.isOpen_image_of_subset_source hpatchOpen inter_subset_right
  have hcoordinateNonempty : coordinatePatch.Nonempty :=
    ⟨chart center, center, hcenterPatch, rfl⟩
  have htarget : coordinatePatch ⊆ (extChartAt (𝓡 2) center).target := by
    rintro coordinate ⟨point, hpoint, rfl⟩
    change (extChartAt (𝓡 2) center) point ∈ (extChartAt (𝓡 2) center).target
    apply (extChartAt (𝓡 2) center).map_source
    simpa only [extChartAt_source] using hpoint.2
  have hsource : (extChartAt (𝓡 2) center).symm '' coordinatePatch ⊆ region := by
    rintro point ⟨coordinate, ⟨original, horiginal, rfl⟩, rfl⟩
    change (chartAt SurfacePoint center).symm ((chartAt SurfacePoint center) original) ∈ region
    rw [(chartAt SurfacePoint center).left_inv horiginal.2]
    exact horiginal.1
  have hpositive : 0 < (volume : Measure SurfacePoint) coordinatePatch :=
    hcoordinateOpen.measure_pos volume hcoordinateNonempty
  have hdensity : AEStronglyMeasurable
      (surface.chartAreaDensity data center) (volume.restrict coordinatePatch) := by
    apply ContinuousOn.aestronglyMeasurable _ hcoordinateOpen.measurableSet
    intro coordinate hcoordinate
    exact (surface.chartAreaDensity_contDiffAt data center (htarget hcoordinate)).continuousAt.continuousWithinAt
  intro hzero
  have hpatchZero : surface.inducedAreaMeasure data
      ((extChartAt (𝓡 2) center).symm '' coordinatePatch) = 0 :=
    measure_mono_null hsource hzero
  rw [surface.inducedAreaMeasure_chart_image data center hcoordinateOpen.measurableSet htarget]
    at hpatchZero
  have hdensityZero : ∀ᵐ coordinate ∂volume,
      coordinate ∈ coordinatePatch →
        ENNReal.ofReal (surface.chartAreaDensity data center coordinate) = 0 :=
    (setLIntegral_eq_zero_iff' hcoordinateOpen.measurableSet hdensity.aemeasurable.ennreal_ofReal).mp
      hpatchZero
  have houtside : ∀ᵐ coordinate ∂volume, coordinate ∉ coordinatePatch := by
    filter_upwards [hdensityZero] with coordinate hzeroDensity hcoordinate
    exact (ENNReal.ofReal_pos.mpr (surface.chartAreaDensity_pos data center (htarget hcoordinate))).ne'
      (hzeroDensity hcoordinate)
  have hmeasureZero : (volume : Measure SurfacePoint) coordinatePatch = 0 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using houtside
  exact hpositive.ne' hmeasureZero

end

end JSPPenrose.EmbeddedSurface
