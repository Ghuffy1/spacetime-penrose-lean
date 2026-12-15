module

public import JSPPenrose.CoordinateFrame

/-!
The coordinate Christoffel formula for the actual Levi-Civita connection.
The proof uses the commuting coordinate frame and the Koszul formula.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Manifold Module Matrix
open scoped Manifold ContDiff BigOperators

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem connection_coordinate_pairing (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i j l : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.metric.inner (coordinateChart.chart.symm x)
      (data.connection (coordinateChart.coordinateVector j) (coordinateChart.chart.symm x)
        (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)))
      (coordinateChart.coordinateVector l (coordinateChart.chart.symm x)) =
      (partialDerivative i (fun z => coordinateChart.metricInCoordinates data z l j) x +
        partialDerivative j (fun z => coordinateChart.metricInCoordinates data z i l) x -
        partialDerivative l (fun z => coordinateChart.metricInCoordinates data z i j) x) / 2 := by
  have hy := coordinateChart.chart.map_target hx
  have hfield (a : SpatialIndex) :=
    (coordinateChart.coordinateVector_smoothAt a hy).mdifferentiableAt (by simp)
  rw [data.connection_pairing_eq_koszul (hfield i) (hfield j) (hfield l)]
  simp only [SmoothInitialData.koszulExpression,
    coordinateChart.coordinateMetric_derivative data i j l hx,
    coordinateChart.coordinateMetric_derivative data j l i hx,
    coordinateChart.coordinateMetric_derivative data l i j hx,
    coordinateChart.coordinateVector_commute i l hy, coordinateChart.coordinateVector_commute j i hy,
    coordinateChart.coordinateVector_commute l j hy, map_zero, sub_zero, add_zero]
  have hjl : (fun z => coordinateChart.metricInCoordinates data z j l) =
      (fun z => coordinateChart.metricInCoordinates data z l j) := by
    funext z
    exact coordinateChart.metricInCoordinates_symmetric data z j l
  have hli : (fun z => coordinateChart.metricInCoordinates data z l i) =
      (fun z => coordinateChart.metricInCoordinates data z i l) := by
    funext z
    exact coordinateChart.metricInCoordinates_symmetric data z l i
  rw [hjl, hli]

theorem connection_coordinate_formula (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i j : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.connection (coordinateChart.coordinateVector j) (coordinateChart.chart.symm x)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm x)) =
      ∑ a, coordinateChristoffel (coordinateChart.metricInCoordinates data) x a i j •
        coordinateChart.coordinateVector a (coordinateChart.chart.symm x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let basis := coordinateChart.coordinateBasis hx
  let vector := data.connection (coordinateChart.coordinateVector j) (coordinateChart.chart.symm x)
    (coordinateChart.coordinateVector i (coordinateChart.chart.symm x))
  have hrepr (a : SpatialIndex) : basis.repr vector a =
      coordinateChristoffel (coordinateChart.metricInCoordinates data) x a i j := by
    rw [congrFun (MetricContraction.basis_repr_eq_inverse_gram basis vector) a]
    change ∑ l, (Matrix.gram ℝ (coordinateChart.coordinateBasis hx))⁻¹ a l *
      data.metric.inner (coordinateChart.chart.symm x) vector (coordinateChart.coordinateBasis hx l) = _
    rw [coordinateChart.gram_coordinateBasis data hx]
    simp only [← coordinateChart.coordinateVector_eq_basis]
    simp_rw [vector, coordinateChart.connection_coordinate_pairing data i j _ hx]
    unfold coordinateChristoffel
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    vector = ∑ a, basis.repr vector a • basis a := (basis.sum_repr vector).symm
    _ = _ := by
      simp only [hrepr, basis, ← coordinateChart.coordinateVector_eq_basis]

end SmoothCoordinateChart

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem connection_coordinate_pairing (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i j l : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.metric.inner (endChart.chart.symm x)
      (data.connection (endChart.coordinateVector j) (endChart.chart.symm x)
        (endChart.coordinateVector i (endChart.chart.symm x)))
      (endChart.coordinateVector l (endChart.chart.symm x)) =
      (partialDerivative i (fun z => endChart.metricInCoordinates data z l j) x +
        partialDerivative j (fun z => endChart.metricInCoordinates data z i l) x -
        partialDerivative l (fun z => endChart.metricInCoordinates data z i j) x) / 2 :=
  SmoothCoordinateChart.connection_coordinate_pairing
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (i := i) (j := j) (l := l)
    (x := x) (hx := hx)

theorem connection_coordinate_formula (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (i j : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.connection (endChart.coordinateVector j) (endChart.chart.symm x)
      (endChart.coordinateVector i (endChart.chart.symm x)) =
      ∑ a, coordinateChristoffel (endChart.metricInCoordinates data) x a i j •
        endChart.coordinateVector a (endChart.chart.symm x) :=
  SmoothCoordinateChart.connection_coordinate_formula
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (i := i) (j := j) (x := x)
    (hx := hx)

end AsymptoticEnd


end

end JSPPenrose
