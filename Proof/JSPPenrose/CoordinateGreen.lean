module

public import JSPPenrose.CoordinateNormalFlux
public import JSPPenrose.HalfSpaceBoundaryFlux

/-!
The scalar Green formula in a smooth Euclidean chart over the positive
coordinate half-space. The face uses the negative unit gradient of the
first coordinate, with the tangential metric area density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def scalarFlux (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) : SpatialPoint → CartesianPoint :=
  laplacianFluxVector (chart.metricInCoordinates data) (function ∘ chart.chart.symm)

theorem scalarFlux_components (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point))
    (index : SpatialIndex) :
    chart.scalarFlux data function point index =
      Real.sqrt (chart.metricInCoordinates data point).det *
        chart.vectorInCoordinates (data.gradient function) point index := by
  change laplacianFluxVector (chart.metricInCoordinates data)
      (function ∘ chart.chart.symm) point index = _
  rw [chart.gradient_components data function hpoint hfunction index]
  simp only [laplacianFluxVector, coordinateGradient, weightedInverseMetric,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem scalarFlux_contDiffAt_one (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    ContDiffAt ℝ 1 (chart.scalarFlux data function) point :=
  laplacianFluxVector_contDiffAt_one (chart.metricInCoordinates_contDiffAt data hpoint)
    (chart.scalar_contDiffAt_of_contMDiffAt_two function hpoint hfunction)
    (chart.metricInCoordinates_posDef data hpoint).det_pos

theorem spatialDivergence_scalarFlux (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    spatialDivergence (chart.scalarFlux data function) point =
      Real.sqrt (chart.metricInCoordinates data point).det *
        data.laplacian function (chart.chart.symm point) := by
  change spatialDivergence (laplacianFluxVector (chart.metricInCoordinates data)
    (function ∘ chart.chart.symm)) point = _
  rw [spatialDivergence_laplacianFlux_two (chart.metricInCoordinates_contDiffAt data hpoint)
    (chart.scalar_contDiffAt_of_contMDiffAt_two function hpoint hfunction)
    (chart.metricInCoordinates_posDef data hpoint).det_pos
    (chart.metricInCoordinates_symmetric data),
    ← chart.laplacian_eq_coordinates_of_contMDiffAt_two data function hpoint hfunction]

theorem test_scalarFlux_pairing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point))
    (htest : DifferentiableAt ℝ test point) :
    (∑ index, partialDerivative index test point * chart.scalarFlux data function point index) =
      Real.sqrt (chart.metricInCoordinates data point).det *
        mvfderiv (I := 𝓡∂ 3) (test ∘ chart.chart) (chart.chart.symm point)
          (data.gradient function (chart.chart.symm point)) := by
  have hexpand (vector : SpatialPoint) : vector = ∑ index, vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  have hlinear : fderiv ℝ test point
      (chart.vectorInCoordinates (data.gradient function) point) =
        ∑ index, chart.vectorInCoordinates (data.gradient function) point index *
          partialDerivative index test point := by
    conv_lhs => rw [hexpand (chart.vectorInCoordinates (data.gradient function) point)]
    simp only [map_sum, map_smul, smul_eq_mul, partialDerivative]
  have htestAt := htest.mdifferentiableAt
  rw [← chart.chart.right_inv hpoint] at htestAt
  have hchain := mvfderiv_comp_apply (chart.chart.symm point) htestAt
    (chart.chart_differentiable.mdifferentiableAt (chart.chart.map_target hpoint))
    (data.gradient function (chart.chart.symm point))
  rw [mvfderiv_eq_fderiv, chart.chart.right_inv hpoint] at hchain
  change mvfderiv (I := 𝓡∂ 3) (test ∘ chart.chart) (chart.chart.symm point)
      (data.gradient function (chart.chart.symm point)) =
    fderiv ℝ test point (chart.vectorInCoordinates (data.gradient function) point) at hchain
  rw [hchain, hlinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [chart.scalarFlux_components data function hpoint hfunction index]
  ring

theorem integral_laplacian_test_with_coordinate_face
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htarget : ∀ point ∈ tsupport test, 0 ≤ point 0 → point ∈ chart.chart.target)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) :
    Integrable (fun coordinate : Fin 2 → ℝ =>
      let point := HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate
      test point * (Real.sqrt (tangentialMetric (chart.metricInCoordinates data point)).det *
        (-mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
          (data.unitGradient chart.normalCoordinate (chart.chart.symm point))))) volume ∧
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point * chart.scalarFlux data function point index) +
        test point * (Real.sqrt (chart.metricInCoordinates data point).det *
          data.laplacian function (chart.chart.symm point)))
      {point : SpatialPoint | 0 < point 0} volume ∧
    (∫ point in {point : SpatialPoint | 0 < point 0},
      (∑ index, partialDerivative index test point * chart.scalarFlux data function point index) +
        test point * (Real.sqrt (chart.metricInCoordinates data point).det *
          data.laplacian function (chart.chart.symm point))) =
      ∫ coordinate : Fin 2 → ℝ,
        let point := HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate
        test point * (Real.sqrt (tangentialMetric (chart.metricInCoordinates data point)).det *
          (-mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
            (data.unitGradient chart.normalCoordinate (chart.chart.symm point)))) := by
  let source : SpatialPoint → ℝ := fun point =>
    -(Real.sqrt (chart.metricInCoordinates data point).det *
      data.laplacian function (chart.chart.symm point))
  obtain ⟨hface, hbulk, hidentity⟩ := HalfSpaceClassicalWeakForm.spatial_test_defect_eq_boundary_flux 0
    (chart.scalarFlux data function) source test htest hsupport
    (fun point hpoint hnonnegative =>
      (chart.scalarFlux_contDiffAt_one data function
        (htarget point hpoint hnonnegative) (hfunction _)).contDiffWithinAt)
    (fun point hpoint hpositive => by
      rw [chart.spatialDivergence_scalarFlux data function
        (htarget point hpoint hpositive.le) (hfunction _)]
      simp only [source, neg_neg])
  let face : (Fin 2 → ℝ) → ℝ := fun coordinate =>
    let point := HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate
    test point * (Real.sqrt (tangentialMetric (chart.metricInCoordinates data point)).det *
      (-mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
        (data.unitGradient chart.normalCoordinate (chart.chart.symm point))))
  have hfaceEq (coordinate : Fin 2 → ℝ) : face coordinate =
      -(test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        chart.scalarFlux data function (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0) := by
    dsimp only [face]
    by_cases hpoint : HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate ∈ tsupport test
    · have hzero := HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal 0 coordinate
      have hnormal := chart.scalar_flux_normal data function
        (htarget _ hpoint hzero.ge) ((hfunction _).mdifferentiableAt (by simp))
      change chart.scalarFlux data function
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0 = _ at hnormal
      rw [hnormal]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint, zero_mul, zero_mul, neg_zero]
  have hfaceIntegrable : Integrable face volume :=
    hface.neg.congr (Filter.Eventually.of_forall fun coordinate => (hfaceEq coordinate).symm)
  have hfaceIntegral : (∫ coordinate, face coordinate) =
      -(∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          chart.scalarFlux data function (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0) := by
    simpa only [integral_neg] using integral_congr_ae (Filter.Eventually.of_forall hfaceEq)
  refine ⟨hfaceIntegrable, ?_, ?_⟩
  · simpa only [source, mul_neg, sub_neg_eq_add] using hbulk
  · change _ = ∫ coordinate, face coordinate
    rw [hfaceIntegral]
    simpa only [source, mul_neg, sub_neg_eq_add] using hidentity

end

end JSPPenrose.SmoothCoordinateChart
