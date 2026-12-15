module

public import JSPPenrose.LocalCoordinateScalarCurvature
public import JSPPenrose.CoordinateConstraintLocality

/-!
Intrinsic constraint densities can be evaluated in any smooth chart using
metric and tensor fields that agree with the actual fields near the point.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem momentumCovector_inverseDifferential (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (vector : SpatialPoint) :
    data.momentumCovector (chart.chart.symm point) (chart.inverseDifferential point vector) =
      ∑ index, momentumDensity (chart.metricInCoordinates data) (chart.tensorInCoordinates data)
        point index * vector index := by
  have hexpand : vector = ∑ index : SpatialIndex, vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  calc
    _ = data.momentumCovector (chart.chart.symm point)
        (chart.inverseDifferential point (∑ index : SpatialIndex, vector index • spatialDirection index)) :=
      congrArg (fun argument => data.momentumCovector (chart.chart.symm point)
        (chart.inverseDifferential point argument)) hexpand
    _ = ∑ index : SpatialIndex, vector index *
        data.momentumCovector (chart.chart.symm point)
          (chart.inverseDifferential point (spatialDirection index)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro index _
      rw [← chart.coordinateVector_in_chart index hpoint,
        chart.momentumCovector_eq_coordinates data index hpoint]
      ring

theorem constraint_densities_of_germs (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    {metric tensor : TensorField}
    (hmetric : chart.metricInCoordinates data =ᶠ[𝓝 point] metric)
    (htensor : chart.tensorInCoordinates data =ᶠ[𝓝 point] tensor) :
    data.scalarCurvature (chart.chart.symm point) = coordinateScalarCurvature metric point ∧
      data.intrinsicEnergyDensity (chart.chart.symm point) = energyDensity metric tensor point ∧
      (∀ vector : SpatialPoint,
        data.momentumCovector (chart.chart.symm point) (chart.inverseDifferential point vector) =
          ∑ index, momentumDensity metric tensor point index * vector index) ∧
      data.intrinsicMomentumNormSq (chart.chart.symm point) = momentumNormSq metric tensor point ∧
      (data.intrinsicDominantEnergyAt (chart.chart.symm point) ↔ dominantEnergyAt metric tensor point) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (chart.scalarCurvature_eq_coordinates data hpoint).trans
      (coordinateScalarCurvature_congr hmetric)
  · exact (chart.intrinsicEnergyDensity_eq_coordinates data hpoint).trans
      (energyDensity_congr hmetric htensor)
  · intro vector
    rw [chart.momentumCovector_inverseDifferential data hpoint vector]
    simp only [momentumDensity_congr hmetric htensor]
  · exact (chart.intrinsicMomentumNormSq_eq_coordinates data hpoint).trans
      (momentumNormSq_congr hmetric htensor)
  · exact (chart.intrinsicDominantEnergyAt_iff_coordinates data hpoint).trans
      (dominantEnergyAt_congr hmetric htensor)

end

end JSPPenrose.SmoothCoordinateChart
