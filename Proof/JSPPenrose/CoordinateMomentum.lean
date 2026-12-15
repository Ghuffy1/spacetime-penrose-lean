module

public import JSPPenrose.CoordinateConnection
public import JSPPenrose.ContractionRegularity

/-!
Coordinate correspondence for the momentum constraint. The connection and
tensor derivatives come from the original smooth initial data.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem secondFundamentalDerivative_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (a b i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.secondFundamentalDerivative (endChart.chart.symm x)
      (endChart.coordinateVector a (endChart.chart.symm x))
      (endChart.coordinateVector b (endChart.chart.symm x))
      (endChart.coordinateVector i (endChart.chart.symm x)) =
      partialDerivative a (fun z => endChart.tensorInCoordinates data z b i) x -
        (∑ c, coordinateChristoffel (endChart.metricInCoordinates data) x c a b *
          endChart.tensorInCoordinates data x c i) -
        (∑ c, coordinateChristoffel (endChart.metricInCoordinates data) x c a i *
          endChart.tensorInCoordinates data x b c) := by
  have hy := endChart.chart.map_target hx
  have hfield (j : SpatialIndex) :=
    (endChart.coordinateVector_smoothAt j hy).mdifferentiableAt (by simp)
  rw [data.secondFundamentalDerivative_apply _ (hfield b) (hfield i)]
  unfold SmoothInitialData.tensorDerivativeOnFields
  rw [endChart.coordinateTensor_derivative data a b i hx,
    endChart.connection_coordinate_formula data a b hx,
    endChart.connection_coordinate_formula data a i hx]
  have hentry (c d : SpatialIndex) :
      data.secondFundamentalForm (endChart.chart.symm x)
        (endChart.coordinateVector c (endChart.chart.symm x))
        (endChart.coordinateVector d (endChart.chart.symm x)) =
      endChart.tensorInCoordinates data x c d := by
    rw [endChart.coordinateVector_in_chart c hx, endChart.coordinateVector_in_chart d hx]
    rfl
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hentry]

theorem intrinsicDivergence_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicDivergence (endChart.chart.symm x)
      (endChart.coordinateVector i (endChart.chart.symm x)) =
      tensorDivergence (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x i := by
  rw [endChart.intrinsicDivergence_eq_coordinateBasis data hx]
  simp only [← endChart.coordinateVector_eq_basis,
    endChart.secondFundamentalDerivative_eq_coordinates data _ _ _ hx]
  rfl

theorem intrinsicTrace_derivative_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm)
      (endChart.chart.symm x) (endChart.coordinateVector i (endChart.chart.symm x)) =
      partialDerivative i
        (tensorTrace (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) x := by
  apply endChart.coordinateVector_derivative_of_eq i hx
    ((data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).mdifferentiableAt (by simp))
  intro z hz
  simpa only [AsymptoticEnd.tensorComponents_secondFundamentalForm] using
    endChart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hz

theorem momentumCovector_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.momentumCovector (endChart.chart.symm x)
      (endChart.coordinateVector i (endChart.chart.symm x)) =
      momentumDensity (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x i := by
  rw [data.momentumCovector_apply, endChart.intrinsicDivergence_eq_coordinates data i hx,
    endChart.intrinsicTrace_derivative_eq_coordinates data i hx]
  rfl

theorem intrinsicMomentumNormSq_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicMomentumNormSq (endChart.chart.symm x) =
      momentumNormSq (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x := by
  rw [endChart.intrinsicMomentumNormSq_eq_coordinateBasis data hx]
  simp only [← endChart.coordinateVector_eq_basis, endChart.momentumCovector_eq_coordinates data _ hx]
  rfl

end AsymptoticEnd

end

end JSPPenrose
