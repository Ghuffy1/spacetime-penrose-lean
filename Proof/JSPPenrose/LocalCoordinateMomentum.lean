module

public import JSPPenrose.CoordinateConnection
public import JSPPenrose.ContractionRegularity

/-!
Local coordinate correspondence for the momentum constraint. The connection and
tensor derivatives come from the original smooth initial data.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem secondFundamentalDerivative_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (a b i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.secondFundamentalDerivative (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector a (coordinateChart.chart.symm x))
      (coordinateChart.coordinateVector b (coordinateChart.chart.symm x))
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      partialDerivative a (fun z => coordinateChart.tensorInCoordinates data z b i) x -
        (∑ c, coordinateChristoffel (coordinateChart.metricInCoordinates data) x c a b *
          coordinateChart.tensorInCoordinates data x c i) -
        (∑ c, coordinateChristoffel (coordinateChart.metricInCoordinates data) x c a i *
          coordinateChart.tensorInCoordinates data x b c) := by
  have hy := coordinateChart.chart.map_target hx
  have hfield (j : SpatialIndex) :=
    (coordinateChart.coordinateVector_smoothAt j hy).mdifferentiableAt (by simp)
  rw [data.secondFundamentalDerivative_apply _ (hfield b) (hfield i)]
  unfold SmoothInitialData.tensorDerivativeOnFields
  rw [coordinateChart.coordinateTensor_derivative data a b i hx,
    coordinateChart.connection_coordinate_formula data a b hx,
    coordinateChart.connection_coordinate_formula data a i hx]
  have hentry (c d : SpatialIndex) :
      data.secondFundamentalForm (coordinateChart.chart.symm x)
        (coordinateChart.coordinateVector c (coordinateChart.chart.symm x))
        (coordinateChart.coordinateVector d (coordinateChart.chart.symm x)) =
      coordinateChart.tensorInCoordinates data x c d := by
    rw [coordinateChart.coordinateVector_in_chart c hx, coordinateChart.coordinateVector_in_chart d hx]
    rfl
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hentry]

theorem intrinsicDivergence_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicDivergence (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      tensorDivergence (coordinateChart.metricInCoordinates data) (coordinateChart.tensorInCoordinates data) x i := by
  rw [coordinateChart.intrinsicDivergence_eq_coordinateBasis data hx]
  simp only [← coordinateChart.coordinateVector_eq_basis,
    coordinateChart.secondFundamentalDerivative_eq_coordinates data _ _ _ hx]
  rfl

theorem intrinsicTrace_derivative_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm)
      (coordinateChart.chart.symm x) (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      partialDerivative i
        (tensorTrace (coordinateChart.metricInCoordinates data) (coordinateChart.tensorInCoordinates data)) x := by
  apply coordinateChart.coordinateVector_derivative_of_eq i hx
    ((data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).mdifferentiableAt (by simp))
  intro z hz
  simpa only [SmoothCoordinateChart.tensorComponents_secondFundamentalForm] using
    coordinateChart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hz

theorem momentumCovector_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.momentumCovector (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      momentumDensity (coordinateChart.metricInCoordinates data) (coordinateChart.tensorInCoordinates data) x i := by
  rw [data.momentumCovector_apply, coordinateChart.intrinsicDivergence_eq_coordinates data i hx,
    coordinateChart.intrinsicTrace_derivative_eq_coordinates data i hx]
  rfl

theorem intrinsicMomentumNormSq_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicMomentumNormSq (coordinateChart.chart.symm x) =
      momentumNormSq (coordinateChart.metricInCoordinates data) (coordinateChart.tensorInCoordinates data) x := by
  rw [coordinateChart.intrinsicMomentumNormSq_eq_coordinateBasis data hx]
  simp only [← coordinateChart.coordinateVector_eq_basis, coordinateChart.momentumCovector_eq_coordinates data _ hx]
  rfl

end SmoothCoordinateChart

end

end JSPPenrose
