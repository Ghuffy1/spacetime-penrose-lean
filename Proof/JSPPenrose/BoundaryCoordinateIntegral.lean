module

public import JSPPenrose.BoundaryCoordinateVolume
public import JSPPenrose.LocalCoordinateIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Actual bulk integrals in sheared boundary coordinates use the metric
determinant density on the open radial half-ball. The normal face is
null for both bulk measures. Smooth gradient pairings and arbitrary
a.e. strongly measurable scalar integrands share the same transport.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M}

local instance boundaryCoordinateIntegralMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryCoordinateIntegralBorelSpace : BorelSpace M := ⟨rfl⟩

theorem regularityDensity_continuousOn_openCoordinateRegion (patch : BoundaryScalarPatch data) :
    ContinuousOn (fun point => Real.sqrt (patch.regularityMetric point).det)
      patch.openCoordinateRegion := by
  have hmetric : ContinuousOn patch.regularityMetric
      (closedBall patch.base patch.radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
    intro point hpoint
    exact (((patch.regularityMetric_smooth_and_positive le_rfl).1 point hpoint).continuousWithinAt).mono
      inter_subset_right
  have hdet : Continuous (fun matrix : Matrix SpatialIndex SpatialIndex ℝ => Real.sqrt matrix.det) :=
    continuous_id.matrix_det.sqrt
  apply (hdet.comp_continuousOn hmetric).mono
  intro point hpoint
  refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
  change 0 ≤ point (0 : SpatialIndex)
  have hrange := hpoint.2
  rwa [range_modelWithCornersEuclideanHalfSpace] at hrange

theorem aestronglyMeasurable_coordinateVolume_of_continuousOn
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    {function : SpatialPoint → ℝ} (hfunction : ContinuousOn function patch.openCoordinateRegion) :
    AEStronglyMeasurable function patch.coordinateVolume := by
  rw [patch.coordinateVolume_eq endChart]
  exact hfunction.aestronglyMeasurable patch.openCoordinateRegion_measurable

theorem integral_volumeDensity (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (function : SpatialPoint → ℝ)
    (hmeasurable : AEStronglyMeasurable function patch.coordinateVolume) :
    (∫ point in patch.coordinates.domain, function (patch.coordinates.coordinate point) ∂data.volume) =
      ∫ point in patch.openCoordinateRegion,
        Real.sqrt (patch.regularityMetric point).det * function point := by
  have hcoordinate : AEMeasurable patch.coordinates.coordinate
      (data.volume.restrict patch.coordinates.domain) :=
    patch.coordinates.coordinate_smooth.continuousOn.aemeasurable
      patch.coordinates.domain_open.measurableSet
  have hmap : (∫ point, function point ∂patch.coordinateVolume) =
      ∫ point in patch.coordinates.domain, function (patch.coordinates.coordinate point) ∂data.volume :=
    integral_map hcoordinate hmeasurable
  rw [← hmap, patch.coordinateVolume_eq endChart]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (patch.regularityDensity_continuousOn_openCoordinateRegion.aemeasurable
      patch.openCoordinateRegion_measurable).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) function
    patch.openCoordinateRegion_measurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change (ENNReal.ofReal (Real.sqrt (patch.regularityMetric point).det)).toReal • function point =
      Real.sqrt (patch.regularityMetric point).det * function point
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

theorem integral_parametrization (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (function : M → ℝ)
    (hmeasurable : AEStronglyMeasurable (function ∘ patch.coordinates.parametrization)
      patch.coordinateVolume) :
    (∫ point in patch.coordinates.domain, function point ∂data.volume) =
      ∫ point in patch.openCoordinateRegion,
        Real.sqrt (patch.regularityMetric point).det * function (patch.coordinates.parametrization point) := by
  calc
    _ = ∫ point in patch.coordinates.domain,
        (function ∘ patch.coordinates.parametrization) (patch.coordinates.coordinate point) ∂data.volume := by
      apply setIntegral_congr_fun patch.coordinates.domain_open.measurableSet
      intro point hpoint
      change function point = function (patch.coordinates.parametrization (patch.coordinates.coordinate point))
      rw [patch.coordinates.parametrization_coordinate point hpoint]
    _ = _ := patch.integral_volumeDensity endChart (function ∘ patch.coordinates.parametrization) hmeasurable

theorem integral_gradient_pairing_coordinates
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) :
    (∫ point in patch.coordinates.domain,
      ManifoldMixedGraph.scalarGradientPairingDensity data first second point ∂data.volume) =
      ∫ point in patch.openCoordinateRegion, Real.sqrt (patch.regularityMetric point).det *
        inner ℝ (coordinatePrincipal patch.regularityMetric point
          (gradient (first ∘ patch.coordinates.parametrization) point))
          (gradient (second ∘ patch.coordinates.parametrization) point) := by
  have hcontinuous : ContinuousOn
      (ManifoldMixedGraph.scalarGradientPairingDensity data first second ∘ patch.coordinates.parametrization)
      patch.openCoordinateRegion :=
    (ManifoldMixedGraph.scalarGradientPairingDensity_continuous data first second hfirst hsecond).comp_continuousOn
      (patch.coordinates.parametrization_smooth.continuousOn.mono
        (fun point hpoint => ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩))
  have hmeasurable := patch.aestronglyMeasurable_coordinateVolume_of_continuousOn endChart hcontinuous
  rw [patch.integral_parametrization endChart
    (ManifoldMixedGraph.scalarGradientPairingDensity data first second) hmeasurable]
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem patch.openCoordinateRegion_measurable,
    ae_restrict_of_ae hnonzero] with point hpoint hzero
  have hpositive : 0 < point (0 : SpatialIndex) := by
    have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
      have hrange := hpoint.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hrange
    exact lt_of_le_of_ne hnonnegative (Ne.symm hzero)
  have htarget := patch.mem_interiorCoordinateChart_target le_rfl
    (show point ∈ closedBall patch.base patch.radius ∩ upperHalfSpace (0 : SpatialIndex) from
      ⟨ball_subset_closedBall hpoint.1, hpositive⟩)
  have hpairing := patch.interiorCoordinateChart.gradient_pairing_coordinates_at data first second htarget
    (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
  have hinversePoint : patch.interiorCoordinateChart.chart.symm point =
      patch.coordinates.parametrization point :=
    congrFun patch.interiorCoordinateChart_inverse point
  rw [hinversePoint] at hpairing
  simp only [patch.interiorCoordinateChart_inverse] at hpairing
  have hprincipalAt : coordinatePrincipal
      (patch.interiorCoordinateChart.metricInCoordinates data) point =
        coordinatePrincipal patch.regularityMetric point := by
    change Elliptic.matrixCLM ((patch.interiorCoordinateChart.metricInCoordinates data point)⁻¹) =
      Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹)
    rw [patch.interiorCoordinateChart_metric htarget]
  rw [hprincipalAt] at hpairing
  change Real.sqrt (patch.regularityMetric point).det *
      data.metric.inner (patch.coordinates.parametrization point)
        (data.gradient first (patch.coordinates.parametrization point))
        (data.gradient second (patch.coordinates.parametrization point)) = _
  rw [hpairing]

end

end JSPPenrose.BoundaryScalarPatch
