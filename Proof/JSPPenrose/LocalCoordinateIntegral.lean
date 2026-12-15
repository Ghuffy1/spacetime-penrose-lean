module

public import JSPPenrose.LocalCoordinateVolumeFormula
public import JSPPenrose.IntrinsicScalarEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Intrinsic integrals and the gradient bilinear form in an actual interior
coordinate chart. The measure used here is the normalized metric volume
from the initial data. Its determinant density is proved by the preceding
local change-of-volume theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localCoordinateIntegralMeasurableSpace : MeasurableSpace M := borel M
local instance localCoordinateIntegralBorelSpace : BorelSpace M := ⟨rfl⟩

theorem aestronglyMeasurable_coordinateVolume_of_continuousOn
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {function : SpatialPoint → ℝ} (hfunction : ContinuousOn function chart.chart.target) :
    AEStronglyMeasurable function (chart.coordinateVolume data) := by
  rw [chart.coordinateVolume_eq data hinterior]
  exact hfunction.aestronglyMeasurable chart.chart.open_target.measurableSet

theorem integral_volumeDensity (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (function : SpatialPoint → ℝ)
    (hmeasurable : AEStronglyMeasurable function (chart.coordinateVolume data)) :
    (∫ point in chart.chart.source, function (chart.chart point) ∂data.volume) =
      ∫ point in chart.chart.target, chart.volumeDensity data point * function point := by
  have hcoordinate : AEMeasurable chart.chart (data.volume.restrict chart.chart.source) :=
    chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet
  have hmap : (∫ point, function point ∂chart.coordinateVolume data) =
      ∫ point in chart.chart.source, function (chart.chart point) ∂data.volume :=
    integral_map hcoordinate hmeasurable
  rw [← hmap, chart.coordinateVolume_eq data hinterior]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    ((chart.volumeDensity_continuousOn data).aemeasurable
      chart.chart.open_target.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    function chart.chart.open_target.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change (ENNReal.ofReal (chart.volumeDensity data point)).toReal • function point =
      chart.volumeDensity data point * function point
    rw [ENNReal.toReal_ofReal (chart.volumeDensity_nonneg data point), smul_eq_mul]

theorem gradient_pairing_coordinates_at (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (first second : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (chart.chart.symm point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (chart.chart.symm point)) :
    data.metric.inner (chart.chart.symm point)
      (data.gradient first (chart.chart.symm point)) (data.gradient second (chart.chart.symm point)) =
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
        (gradient (first ∘ chart.chart.symm) point))
        (gradient (second ∘ chart.chart.symm) point) := by
  rw [data.metric.symm, data.gradient_pairing,
    chart.gradient_eq_coordinates_at data first hpoint hfirst]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [chart.coordinateVector_derivative _ hpoint hsecond]
  simp only [coordinateGradient, Finset.sum_mul, PiLp.inner_apply, Real.inner_apply,
    coordinatePrincipal, Elliptic.matrixCLM_apply, gradient_coordinate_apply, Finset.sum_mul]

theorem integral_gradient_pairing_coordinates (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) :
    (∫ point in chart.chart.source,
      ManifoldMixedGraph.scalarGradientPairingDensity data first second point ∂data.volume) =
      ∫ point in chart.chart.target, chart.volumeDensity data point *
        inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point
          (gradient (first ∘ chart.chart.symm) point))
          (gradient (second ∘ chart.chart.symm) point) := by
  have hmeasurable : AEStronglyMeasurable
      (ManifoldMixedGraph.scalarGradientPairingDensity data first second ∘ chart.chart.symm)
      (chart.coordinateVolume data) :=
    chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
      ((ManifoldMixedGraph.scalarGradientPairingDensity_continuous data first second hfirst hsecond).comp_continuousOn
        chart.chart.continuousOn_symm)
  have h := chart.integral_volumeDensity data hinterior
    (ManifoldMixedGraph.scalarGradientPairingDensity data first second ∘ chart.chart.symm)
    hmeasurable
  calc
    _ = ∫ point in chart.chart.source,
        (ManifoldMixedGraph.scalarGradientPairingDensity data first second ∘ chart.chart.symm)
          (chart.chart point) ∂data.volume := by
      apply setIntegral_congr_fun chart.chart.open_source.measurableSet
      intro point hpoint
      change ManifoldMixedGraph.scalarGradientPairingDensity data first second point =
        ManifoldMixedGraph.scalarGradientPairingDensity data first second
          (chart.chart.symm (chart.chart point))
      rw [chart.chart.left_inv hpoint]
    _ = ∫ point in chart.chart.target, chart.volumeDensity data point *
        (ManifoldMixedGraph.scalarGradientPairingDensity data first second ∘ chart.chart.symm) point := h
    _ = _ := by
      apply setIntegral_congr_fun chart.chart.open_target.measurableSet
      intro point hpoint
      dsimp only [Function.comp_def]
      rw [ManifoldMixedGraph.scalarGradientPairingDensity,
        chart.gradient_pairing_coordinates_at data first second hpoint
          (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))]
      rfl

end

end JSPPenrose.SmoothCoordinateChart
