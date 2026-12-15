module

public import JSPPenrose.CoordinateCurvature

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

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinateChristoffel_symmetric (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (x : SpatialPoint) (a i j : SpatialIndex) :
    coordinateChristoffel (endChart.metricInCoordinates data) x a i j =
      coordinateChristoffel (endChart.metricInCoordinates data) x a j i := by
  have hmetric (b c : SpatialIndex) :
      (fun z => endChart.metricInCoordinates data z b c) =
      (fun z => endChart.metricInCoordinates data z c b) := by
    funext z
    exact endChart.metricInCoordinates_symmetric data z b c
  unfold coordinateChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hmetric l j, hmetric i l, hmetric i j]
  ring

theorem riemannComponent_trace (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i j : SpatialIndex) (x : SpatialPoint) :
    (∑ a, endChart.riemannComponent data x a a j i) =
      coordinateRicci (endChart.metricInCoordinates data) x i j := by
  have hterm (a : SpatialIndex) : endChart.riemannComponent data x a a j i =
      (partialDerivative a (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a i j) x -
        partialDerivative j (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a i a) x) +
      ∑ b, (coordinateChristoffel (endChart.metricInCoordinates data) x a a b *
        coordinateChristoffel (endChart.metricInCoordinates data) x b i j -
        coordinateChristoffel (endChart.metricInCoordinates data) x a j b *
        coordinateChristoffel (endChart.metricInCoordinates data) x b i a) := by
    have hji : (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a j i) =
        (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a i j) := by
      funext z
      exact endChart.coordinateChristoffel_symmetric data z a j i
    have hai : (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a a i) =
        (fun z => coordinateChristoffel (endChart.metricInCoordinates data) z a i a) := by
      funext z
      exact endChart.coordinateChristoffel_symmetric data z a a i
    unfold riemannComponent
    rw [hji, hai]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [endChart.coordinateChristoffel_symmetric data x b j i,
      endChart.coordinateChristoffel_symmetric data x b a i]
    ring
  simp only [hterm, Finset.sum_add_distrib, coordinateRicci]

theorem ricciTensor_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i j : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.ricciTensor (endChart.chart.symm x)
      (endChart.coordinateVector i (endChart.chart.symm x))
      (endChart.coordinateVector j (endChart.chart.symm x)) =
      coordinateRicci (endChart.metricInCoordinates data) x i j := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change LinearMap.trace ℝ (SpatialTangent (endChart.chart.symm x)) _ = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (endChart.coordinateBasis hx)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (∑ a, (endChart.coordinateBasis hx).repr
    (data.riemannTensor (endChart.chart.symm x) (endChart.coordinateBasis hx a)
      (endChart.coordinateVector j (endChart.chart.symm x))
      (endChart.coordinateVector i (endChart.chart.symm x))) a) = _
  simp only [← endChart.coordinateVector_eq_basis,
    endChart.riemannTensor_coordinateComponent data _ _ _ _ hx]
  exact endChart.riemannComponent_trace data i j x

theorem scalarCurvature_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.scalarCurvature (endChart.chart.symm x) =
      coordinateScalarCurvature (endChart.metricInCoordinates data) x := by
  rw [SmoothInitialData.scalarCurvature, endChart.intrinsicTrace_eq_coordinates data data.ricciTensor hx]
  have hricci (i j : SpatialIndex) : endChart.tensorComponents data.ricciTensor x i j =
      coordinateRicci (endChart.metricInCoordinates data) x i j := by
    change data.ricciTensor (endChart.chart.symm x)
      (endChart.inverseDifferential x (spatialDirection i))
      (endChart.inverseDifferential x (spatialDirection j)) = _
    rw [← endChart.coordinateVector_in_chart i hx, ← endChart.coordinateVector_in_chart j hx]
    exact endChart.ricciTensor_eq_coordinates data i j hx
  simp only [tensorTrace, coordinateScalarCurvature, hricci]

theorem intrinsicEnergyDensity_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicEnergyDensity (endChart.chart.symm x) =
      energyDensity (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x := by
  unfold SmoothInitialData.intrinsicEnergyDensity energyDensity
  rw [endChart.scalarCurvature_eq_coordinates data hx,
    endChart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hx,
    endChart.intrinsicTensorNormSq_eq_coordinates data data.secondFundamentalForm hx,
    endChart.tensorComponents_secondFundamentalForm data]

theorem intrinsicDominantEnergyAt_iff_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicDominantEnergyAt (endChart.chart.symm x) ↔
      dominantEnergyAt (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x := by
  unfold SmoothInitialData.intrinsicDominantEnergyAt dominantEnergyAt
  rw [endChart.intrinsicMomentumNormSq_eq_coordinates data hx,
    endChart.intrinsicEnergyDensity_eq_coordinates data hx]

end AsymptoticEnd

end

end JSPPenrose
