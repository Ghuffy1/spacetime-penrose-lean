module

public import JSPPenrose.EmbeddedSurfaceCoordinateArea
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The proved surface area density transports scalar integrals between
surface charts and the induced normalized Hausdorff area measure.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [T2Space S]

local instance : MeasurableSpace M := borel _
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel _
local instance : BorelSpace S := ⟨rfl⟩

theorem chartAreaDensity_nonneg (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (point : SurfacePoint) :
    0 ≤ surface.chartAreaDensity data center point := Real.sqrt_nonneg _

theorem chartAreaMeasure_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) :
    surface.chartAreaMeasure data center =
      ((volume : Measure SurfacePoint).withDensity
        (fun point => ENNReal.ofReal (surface.chartAreaDensity data center point))).restrict
          (extChartAt (𝓡 2) center).target := by
  ext region hregion
  have hintersection : MeasurableSet (region ∩ (extChartAt (𝓡 2) center).target) :=
    hregion.inter (isOpen_extChartAt_target center).measurableSet
  have hset : (extChartAt (𝓡 2) center) ⁻¹' region ∩ (extChartAt (𝓡 2) center).source =
      (extChartAt (𝓡 2) center).symm '' (region ∩ (extChartAt (𝓡 2) center).target) := by
    ext point
    constructor
    · rintro ⟨hpoint, hsource⟩
      exact ⟨(extChartAt (𝓡 2) center) point,
        ⟨hpoint, (extChartAt (𝓡 2) center).map_source hsource⟩,
        (extChartAt (𝓡 2) center).left_inv hsource⟩
    · rintro ⟨coordinate, ⟨hcoordinate, htarget⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, (extChartAt (𝓡 2) center).right_inv htarget]
          using hcoordinate,
        (extChartAt (𝓡 2) center).map_target htarget⟩
  rw [chartAreaMeasure, Measure.map_apply_of_aemeasurable
    ((continuousOn_extChartAt center).aemeasurable (isOpen_extChartAt_source center).measurableSet)
      hregion,
    Measure.restrict_apply' (isOpen_extChartAt_source center).measurableSet, hset,
    surface.inducedAreaMeasure_chart_image data center hintersection inter_subset_right,
    Measure.restrict_apply hregion, withDensity_apply _ hintersection]

theorem aestronglyMeasurable_chartAreaMeasure_of_continuousOn
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    {function : SurfacePoint → ℝ}
    (hfunction : ContinuousOn function (extChartAt (𝓡 2) center).target) :
    AEStronglyMeasurable function (surface.chartAreaMeasure data center) := by
  rw [surface.chartAreaMeasure_eq data center]
  exact hfunction.aestronglyMeasurable (isOpen_extChartAt_target center).measurableSet

theorem integral_chartAreaDensity
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    (function : SurfacePoint → ℝ)
    (hmeasurable : AEStronglyMeasurable function (surface.chartAreaMeasure data center)) :
    (∫ point in (extChartAt (𝓡 2) center).source,
      function ((extChartAt (𝓡 2) center) point) ∂surface.inducedAreaMeasure data) =
      ∫ coordinate in (extChartAt (𝓡 2) center).target,
        surface.chartAreaDensity data center coordinate * function coordinate := by
  have hcoordinate : AEMeasurable (extChartAt (𝓡 2) center)
      ((surface.inducedAreaMeasure data).restrict (extChartAt (𝓡 2) center).source) :=
    (continuousOn_extChartAt center).aemeasurable (isOpen_extChartAt_source center).measurableSet
  have hmap : (∫ coordinate, function coordinate ∂surface.chartAreaMeasure data center) =
      ∫ point in (extChartAt (𝓡 2) center).source,
        function ((extChartAt (𝓡 2) center) point) ∂surface.inducedAreaMeasure data :=
    integral_map hcoordinate hmeasurable
  have hdensity : ContinuousOn (surface.chartAreaDensity data center)
      (extChartAt (𝓡 2) center).target :=
    fun _ hpoint => (surface.chartAreaDensity_contDiffAt data center hpoint).continuousAt.continuousWithinAt
  rw [← hmap, surface.chartAreaMeasure_eq data center]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (hdensity.aemeasurable (isOpen_extChartAt_target center).measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    function (isOpen_extChartAt_target center).measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun coordinate => by
    change (ENNReal.ofReal (surface.chartAreaDensity data center coordinate)).toReal •
        function coordinate = surface.chartAreaDensity data center coordinate * function coordinate
    rw [ENNReal.toReal_ofReal (surface.chartAreaDensity_nonneg data center coordinate), smul_eq_mul]

theorem integral_inducedArea_coordinates
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (center : S)
    (function : S → ℝ) (hfunction : Continuous function) :
    (∫ point in (extChartAt (𝓡 2) center).source,
      function point ∂surface.inducedAreaMeasure data) =
      ∫ coordinate in (extChartAt (𝓡 2) center).target,
        surface.chartAreaDensity data center coordinate *
          function ((extChartAt (𝓡 2) center).symm coordinate) := by
  have hmeasurable := surface.aestronglyMeasurable_chartAreaMeasure_of_continuousOn data center
    (hfunction.comp_continuousOn (continuousOn_extChartAt_symm center))
  calc
    _ = ∫ point in (extChartAt (𝓡 2) center).source,
        (function ∘ (extChartAt (𝓡 2) center).symm)
          ((extChartAt (𝓡 2) center) point) ∂surface.inducedAreaMeasure data := by
      apply setIntegral_congr_fun (isOpen_extChartAt_source center).measurableSet
      intro point hpoint
      change function point = function
        ((extChartAt (𝓡 2) center).symm ((extChartAt (𝓡 2) center) point))
      rw [(extChartAt (𝓡 2) center).left_inv hpoint]
    _ = _ := surface.integral_chartAreaDensity data center _ hmeasurable

end

end JSPPenrose.EmbeddedSurface
