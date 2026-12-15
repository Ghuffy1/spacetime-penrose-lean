module

public import JSPPenrose.ConormalBoundaryVolume
public import JSPPenrose.LocalCoordinateIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Actual bulk integrals in sheared boundary coordinates use the metric
determinant density on the open radial half-ball. The normal face is
null for both bulk measures. Arbitrary a.e. strongly measurable scalar
integrands use the same transport.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundaryCoordinateIntegralMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryCoordinateIntegralBorelSpace : BorelSpace M := ⟨rfl⟩

theorem regularityDensity_continuousOn_openCoordinateRegion (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) :
    ContinuousOn (fun point => Real.sqrt ((patch.regularityMetric data) point).det)
      patch.openCoordinateRegion := by
  have hmetric : ContinuousOn (patch.regularityMetric data)
      (closedBall patch.base patch.radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
    patch.regularityMetric_continuousOn data patch.radius_le_outerRadius
  have hdet : Continuous (fun matrix : Matrix SpatialIndex SpatialIndex ℝ => Real.sqrt matrix.det) :=
    continuous_id.matrix_det.sqrt
  apply (hdet.comp_continuousOn hmetric).mono
  intro point hpoint
  refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
  change 0 ≤ point (0 : SpatialIndex)
  have hrange := hpoint.2
  rwa [range_modelWithCornersEuclideanHalfSpace] at hrange

theorem aestronglyMeasurable_coordinateVolume_of_continuousOn
    (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {function : SpatialPoint → ℝ} (hfunction : ContinuousOn function patch.openCoordinateRegion) :
    AEStronglyMeasurable function (patch.coordinateVolume data) := by
  rw [patch.coordinateVolume_eq data endChart]
  exact hfunction.aestronglyMeasurable patch.openCoordinateRegion_measurable

theorem integral_volumeDensity (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function : SpatialPoint → ℝ)
    (hmeasurable : AEStronglyMeasurable function (patch.coordinateVolume data)) :
    (∫ point in patch.coordinates.domain, function (patch.coordinates.coordinate point) ∂data.volume) =
      ∫ point in patch.openCoordinateRegion,
        Real.sqrt ((patch.regularityMetric data) point).det * function point := by
  have hcoordinate : AEMeasurable patch.coordinates.coordinate
      (data.volume.restrict patch.coordinates.domain) :=
    patch.coordinates.coordinate_smooth.continuousOn.aemeasurable
      patch.coordinates.domain_open.measurableSet
  have hmap : (∫ point, function point ∂(patch.coordinateVolume data)) =
      ∫ point in patch.coordinates.domain, function (patch.coordinates.coordinate point) ∂data.volume :=
    integral_map hcoordinate hmeasurable
  rw [← hmap, patch.coordinateVolume_eq data endChart]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    ((patch.regularityDensity_continuousOn_openCoordinateRegion data).aemeasurable
      patch.openCoordinateRegion_measurable).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) function
    patch.openCoordinateRegion_measurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun point => by
    change (ENNReal.ofReal (Real.sqrt ((patch.regularityMetric data) point).det)).toReal • function point =
      Real.sqrt ((patch.regularityMetric data) point).det * function point
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

theorem integral_parametrization (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function : M → ℝ)
    (hmeasurable : AEStronglyMeasurable (function ∘ patch.coordinates.parametrization)
      (patch.coordinateVolume data)) :
    (∫ point in patch.coordinates.domain, function point ∂data.volume) =
      ∫ point in patch.openCoordinateRegion,
        Real.sqrt ((patch.regularityMetric data) point).det * function (patch.coordinates.parametrization point) := by
  calc
    _ = ∫ point in patch.coordinates.domain,
        (function ∘ patch.coordinates.parametrization) (patch.coordinates.coordinate point) ∂data.volume := by
      apply setIntegral_congr_fun patch.coordinates.domain_open.measurableSet
      intro point hpoint
      change function point = function (patch.coordinates.parametrization (patch.coordinates.coordinate point))
      rw [patch.coordinates.parametrization_coordinate point hpoint]
    _ = _ := patch.integral_volumeDensity data endChart (function ∘ patch.coordinates.parametrization) hmeasurable

end

end JSPPenrose.ConormalBoundaryPatch
