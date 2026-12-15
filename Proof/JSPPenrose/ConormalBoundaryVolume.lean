module

public import JSPPenrose.ConormalBoundaryGeometry
public import JSPPenrose.LocalCoordinateVolumeFormula
public import JSPPenrose.ChartVolumeComparison

/-!
The sheared boundary chart has the determinant volume density on its
open radial half-ball. The intrinsic and coordinate normal faces have
zero three-dimensional volume. The resulting exact pushforward uses
the actual boundary coordinate map and parametrization.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundaryCoordinateVolumeMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryCoordinateVolumeBorelSpace : BorelSpace M := ⟨rfl⟩

theorem openCoordinateRegion_measurable (patch : ConormalBoundaryPatch M) :
    MeasurableSet patch.openCoordinateRegion :=
  isOpen_ball.measurableSet.inter (𝓡∂ 3).isClosed_range.measurableSet

theorem parametrization_image_normal_face_volume_zero
    (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {region : Set SpatialPoint} (hregion : region ⊆ patch.openCoordinateRegion) :
    data.volume (patch.coordinates.parametrization ''
      (region ∩ {point : SpatialPoint | point (0 : SpatialIndex) = 0})) = 0 := by
  apply measure_mono_null _ (data.volume_boundary endChart)
  rintro _ ⟨point, hpoint, rfl⟩
  exact patch.parametrization_mem_boundary_of_normal_zero le_rfl
    (ball_subset_closedBall (hregion hpoint.1).1) hpoint.2

theorem volume_image_parametrization
    (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {region : Set SpatialPoint} (hmeasurable : MeasurableSet region)
    (hregion : region ⊆ patch.openCoordinateRegion) :
    data.volume (patch.coordinates.parametrization '' region) =
      ∫⁻ point in region, ENNReal.ofReal (Real.sqrt (patch.regularityMetric data point).det) := by
  let positive := region ∩ upperHalfSpace (0 : SpatialIndex)
  let face := region ∩ {point : SpatialPoint | point (0 : SpatialIndex) = 0}
  have hupperOpen : IsOpen (upperHalfSpace (0 : SpatialIndex)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous
  have hpositive : MeasurableSet positive := hmeasurable.inter hupperOpen.measurableSet
  have hpositiveTarget : positive ⊆ patch.interiorCoordinateChart.chart.target := by
    intro point hpoint
    exact patch.mem_interiorCoordinateChart_target le_rfl
      ⟨ball_subset_closedBall (hregion hpoint.1).1, hpoint.2⟩
  have hsplit : region = positive ∪ face := by
    ext point
    constructor
    · intro hpoint
      have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
        have hmodel := (hregion hpoint).2
        rwa [range_modelWithCornersEuclideanHalfSpace] at hmodel
      rcases lt_or_eq_of_le hnonnegative with hpos | hzero
      · exact Or.inl ⟨hpoint, hpos⟩
      · exact Or.inr ⟨hpoint, hzero.symm⟩
    · rintro (hpoint | hpoint)
      · exact hpoint.1
      · exact hpoint.1
  have hfaceNull : data.volume (patch.coordinates.parametrization '' face) = 0 :=
    patch.parametrization_image_normal_face_volume_zero data endChart hregion
  have hremoveFace : data.volume (patch.coordinates.parametrization '' region) =
      data.volume (patch.coordinates.parametrization '' positive) := by
    apply le_antisymm
    · rw [hsplit, image_union]
      exact (measure_union_le _ _).trans (by rw [hfaceNull, add_zero])
    · exact measure_mono (image_mono inter_subset_left)
  have hpositiveVolume : data.volume (patch.coordinates.parametrization '' positive) =
      ∫⁻ point in positive, ENNReal.ofReal (Real.sqrt (patch.regularityMetric data point).det) := by
    rw [← patch.interiorCoordinateChart_inverse]
    have h := patch.interiorCoordinateChart.volume_image_inverse data
      (fun point hpoint => patch.interiorCoordinateChart_source_subset_interior hpoint)
      hpositive hpositiveTarget
    rw [h]
    apply setLIntegral_congr_fun hpositive
    intro point hpoint
    change ENNReal.ofReal (patch.interiorCoordinateChart.volumeDensity data point) =
      ENNReal.ofReal (Real.sqrt (patch.regularityMetric data point).det)
    rw [patch.interiorCoordinateChart_density data (hpositiveTarget hpoint)]
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  have hsetAE : region =ᵐ[volume] positive := by
    filter_upwards [hnonzero] with point hpoint
    constructor
    · intro hmem
      refine ⟨hmem, ?_⟩
      have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
        have hmodel := (hregion hmem).2
        rwa [range_modelWithCornersEuclideanHalfSpace] at hmodel
      exact lt_of_le_of_ne hnonnegative (Ne.symm hpoint)
    · exact fun hmem => hmem.1
  exact hremoveFace.trans (hpositiveVolume.trans (setLIntegral_congr hsetAE).symm)

def coordinateVolume (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) : Measure SpatialPoint :=
  Measure.map patch.coordinates.coordinate (data.volume.restrict patch.coordinates.domain)

theorem coordinate_preimage_inter_domain (patch : ConormalBoundaryPatch M)
    (region : Set SpatialPoint) :
    patch.coordinates.coordinate ⁻¹' region ∩ patch.coordinates.domain =
      patch.coordinates.parametrization '' (region ∩ patch.openCoordinateRegion) := by
  ext point
  constructor
  · rintro ⟨hregion, hdomain⟩
    refine ⟨patch.coordinates.coordinate point, ⟨hregion, ?_⟩,
      patch.coordinates.parametrization_coordinate point hdomain⟩
    rw [← patch.coordinate_image_domain]
    exact mem_image_of_mem _ hdomain
  · rintro ⟨coordinate, ⟨hregion, hmodel⟩, rfl⟩
    have hdomain := patch.parametrization_mem_domain_of_mem_open_ball hmodel.1 hmodel.2
    refine ⟨?_, hdomain⟩
    change patch.coordinates.coordinate (patch.coordinates.parametrization coordinate) ∈ region
    rw [patch.coordinates.coordinate_parametrization coordinate
      ⟨ball_subset_closedBall hmodel.1, hmodel.2⟩]
    exact hregion

theorem coordinateVolume_eq (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    patch.coordinateVolume data =
      ((volume : Measure SpatialPoint).withDensity
        (fun point => ENNReal.ofReal (Real.sqrt (patch.regularityMetric data point).det))).restrict
          patch.openCoordinateRegion := by
  ext region hmeasurable
  have hintersection : MeasurableSet (region ∩ patch.openCoordinateRegion) :=
    hmeasurable.inter patch.openCoordinateRegion_measurable
  rw [coordinateVolume, Measure.map_apply_of_aemeasurable
    (patch.coordinates.coordinate_smooth.continuousOn.aemeasurable
      patch.coordinates.domain_open.measurableSet) hmeasurable,
    Measure.restrict_apply' patch.coordinates.domain_open.measurableSet,
    patch.coordinate_preimage_inter_domain,
    patch.volume_image_parametrization data endChart hintersection inter_subset_right,
    Measure.restrict_apply hmeasurable, withDensity_apply _ hintersection]

end

end JSPPenrose.ConormalBoundaryPatch
