module

public import JSPPenrose.LocalCoordinateCurvature

/-!
Coordinate correspondence for Ricci curvature, scalar curvature and the
Hamiltonian constraint. Together with the momentum correspondence, these
identities identify the intrinsic and coordinate dominant energy conditions.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Manifold Module Matrix
open scoped Manifold ContDiff BigOperators

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinateChristoffel_symmetric (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (x : SpatialPoint) (a i j : SpatialIndex) :
    coordinateChristoffel (coordinateChart.metricInCoordinates data) x a i j =
      coordinateChristoffel (coordinateChart.metricInCoordinates data) x a j i := by
  have hmetric (b c : SpatialIndex) :
      (fun z => coordinateChart.metricInCoordinates data z b c) =
      (fun z => coordinateChart.metricInCoordinates data z c b) := by
    funext z
    exact coordinateChart.metricInCoordinates_symmetric data z b c
  unfold coordinateChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hmetric l j, hmetric i l, hmetric i j]
  ring

theorem riemannComponent_trace (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i j : SpatialIndex) (x : SpatialPoint) :
    (∑ a, coordinateChart.riemannComponent data x a a j i) =
      coordinateRicci (coordinateChart.metricInCoordinates data) x i j := by
  have hterm (a : SpatialIndex) : coordinateChart.riemannComponent data x a a j i =
      (partialDerivative a (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a i j) x -
        partialDerivative j (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a i a) x) +
      ∑ b, (coordinateChristoffel (coordinateChart.metricInCoordinates data) x a a b *
        coordinateChristoffel (coordinateChart.metricInCoordinates data) x b i j -
        coordinateChristoffel (coordinateChart.metricInCoordinates data) x a j b *
        coordinateChristoffel (coordinateChart.metricInCoordinates data) x b i a) := by
    have hji : (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a j i) =
        (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a i j) := by
      funext z
      exact coordinateChart.coordinateChristoffel_symmetric data z a j i
    have hai : (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a a i) =
        (fun z => coordinateChristoffel (coordinateChart.metricInCoordinates data) z a i a) := by
      funext z
      exact coordinateChart.coordinateChristoffel_symmetric data z a a i
    unfold riemannComponent
    rw [hji, hai]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [coordinateChart.coordinateChristoffel_symmetric data x b j i,
      coordinateChart.coordinateChristoffel_symmetric data x b a i]
    ring
  simp only [hterm, Finset.sum_add_distrib, coordinateRicci]

theorem ricciTensor_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i j : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.ricciTensor (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x))
      (coordinateChart.coordinateVector j (coordinateChart.chart.symm x)) =
      coordinateRicci (coordinateChart.metricInCoordinates data) x i j := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change LinearMap.trace ℝ (SpatialTangent (coordinateChart.chart.symm x)) _ = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (coordinateChart.coordinateBasis hx)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (∑ a, (coordinateChart.coordinateBasis hx).repr
    (data.riemannTensor (coordinateChart.chart.symm x) (coordinateChart.coordinateBasis hx a)
      (coordinateChart.coordinateVector j (coordinateChart.chart.symm x))
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x))) a) = _
  simp only [← coordinateChart.coordinateVector_eq_basis,
    coordinateChart.riemannTensor_coordinateComponent data _ _ _ _ hx]
  exact coordinateChart.riemannComponent_trace data i j x

theorem scalarCurvature_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.scalarCurvature (coordinateChart.chart.symm x) =
      coordinateScalarCurvature (coordinateChart.metricInCoordinates data) x := by
  rw [SmoothInitialData.scalarCurvature, coordinateChart.intrinsicTrace_eq_coordinates data data.ricciTensor hx]
  have hricci (i j : SpatialIndex) : coordinateChart.tensorComponents data.ricciTensor x i j =
      coordinateRicci (coordinateChart.metricInCoordinates data) x i j := by
    change data.ricciTensor (coordinateChart.chart.symm x)
      (coordinateChart.inverseDifferential x (spatialDirection i))
      (coordinateChart.inverseDifferential x (spatialDirection j)) = _
    rw [← coordinateChart.coordinateVector_in_chart i hx, ← coordinateChart.coordinateVector_in_chart j hx]
    exact coordinateChart.ricciTensor_eq_coordinates data i j hx
  simp only [tensorTrace, coordinateScalarCurvature, hricci]

theorem intrinsicEnergyDensity_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicEnergyDensity (coordinateChart.chart.symm x) =
      energyDensity (coordinateChart.metricInCoordinates data) (coordinateChart.tensorInCoordinates data) x := by
  unfold SmoothInitialData.intrinsicEnergyDensity energyDensity
  rw [coordinateChart.scalarCurvature_eq_coordinates data hx,
    coordinateChart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hx,
    coordinateChart.intrinsicTensorNormSq_eq_coordinates data data.secondFundamentalForm hx,
    coordinateChart.tensorComponents_secondFundamentalForm data]

theorem intrinsicDominantEnergyAt_iff_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicDominantEnergyAt (coordinateChart.chart.symm x) ↔
      dominantEnergyAt (coordinateChart.metricInCoordinates data) (coordinateChart.tensorInCoordinates data) x := by
  unfold SmoothInitialData.intrinsicDominantEnergyAt dominantEnergyAt
  rw [coordinateChart.intrinsicMomentumNormSq_eq_coordinates data hx,
    coordinateChart.intrinsicEnergyDensity_eq_coordinates data hx]

end SmoothCoordinateChart

end

end JSPPenrose
