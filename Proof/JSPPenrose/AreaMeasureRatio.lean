import JSPPenrose.AreaCoordinates
import JSPPenrose.AreaWeights

/-! Change of induced area for arbitrary ambient metrics, adapting the chart argument in JSPPenrose.SurfaceConformalArea. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (Y : EmbeddedSurface X S)
    (d D : SmoothInitialData X) (p : S)
local notation "𝕀" => Fin 2
local notation "𝓣" => trivializationAt SurfacePoint (SurfaceTangent : S → Type _)
local notation "𝑒" => EuclideanSpace.basisFun (Fin 2) ℝ

variable [CompactSpace S]
open EmbeddedSurface

theorem measure :
    Y.inducedAreaMeasure D = (Y.inducedAreaMeasure d).withDensity
      (fun y => ENNReal.ofReal (ratio Y d y D)) := by
  letI : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact SurfacePoint S
  let weight : S → ℝ≥0∞ := fun y => ENNReal.ofReal (ratio Y d y D)
  have hweight : Continuous weight :=
    ENNReal.continuous_ofReal.comp (continuous_ratio Y d D)
  have hlocal (center : S) (region : Set S) (hregion : MeasurableSet region)
      (hsource : region ⊆ (extChartAt (𝓡 2) center).source) :
      Y.inducedAreaMeasure D region =
        ((Y.inducedAreaMeasure d).withDensity weight) region := by
    let chart := extChartAt (𝓡 2) center
    have himage := measurableSet_surfaceChart_image center hregion hsource
    have htarget : chart '' region ⊆ chart.target := by
      rintro _ ⟨point, hpoint, rfl⟩
      exact chart.map_source (hsource hpoint)
    have hroundtrip : chart.symm '' (chart '' region) = region := by
      ext point
      constructor
      · rintro ⟨coordinate, ⟨original, horiginal, rfl⟩, rfl⟩
        simpa only [chart.left_inv (hsource horiginal)] using horiginal
      · intro hpoint
        exact ⟨chart point, ⟨point, hpoint, rfl⟩, chart.left_inv (hsource hpoint)⟩
    calc
      Y.inducedAreaMeasure D region =
          ∫⁻ coordinate in chart '' region, ENNReal.ofReal (Y.chartAreaDensity D center coordinate) := by
        have harea := Y.inducedAreaMeasure_chart_image D center himage htarget
        change Y.inducedAreaMeasure D (chart.symm '' (chart '' region)) =
          ∫⁻ coordinate in chart '' region,
            ENNReal.ofReal (Y.chartAreaDensity D center coordinate) at harea
        rw [hroundtrip] at harea
        exact harea
      _ = ∫⁻ coordinate in chart '' region,
          ENNReal.ofReal (Y.chartAreaDensity d center coordinate) * weight (chart.symm coordinate) := by
        apply setLIntegral_congr_fun himage
        intro coordinate _
        change ENNReal.ofReal (Y.chartAreaDensity D center coordinate) =
          ENNReal.ofReal (Y.chartAreaDensity d center coordinate) * weight (chart.symm coordinate)
        change ENNReal.ofReal (Y.coordinateAreaDensity D center (chart.symm coordinate)) =
          ENNReal.ofReal (Y.coordinateAreaDensity d center (chart.symm coordinate)) *
            ENNReal.ofReal (ratio Y d (chart.symm coordinate) D)
        rw [density Y d,ENNReal.ofReal_mul (ratio_nonneg Y d D _)]
        exact mul_comm _ _
      _ = ∫⁻ point in region, weight point ∂Y.inducedAreaMeasure d :=
        (lintegral_inducedArea_chart_weight Y d center weight hweight hregion hsource).symm
      _ = ((Y.inducedAreaMeasure d).withDensity weight) region :=
        (withDensity_apply weight hregion).symm
  ext region hregion
  have hbound (firstMeasure secondMeasure : Measure S)
      (hequal : ∀ center region, MeasurableSet region →
        region ⊆ (extChartAt (𝓡 2) center).source → firstMeasure region = secondMeasure region) :
      firstMeasure region ≤ secondMeasure region := by
    apply GeometricMeasure.measure_le_of_locally_le firstMeasure secondMeasure hregion
      (HereditarilyLindelofSpace.isLindelof region)
    intro center _
    exact ⟨(extChartAt (𝓡 2) center).source,
      (isOpen_extChartAt_source center).mem_nhds (mem_extChartAt_source center),
      fun subset hsubset hsource => (hequal center subset hsubset hsource).le⟩
  exact le_antisymm (hbound _ _ hlocal) (hbound _ _ (fun center subset hs hsource => (hlocal center subset hs hsource).symm))

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
