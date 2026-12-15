module

public import JSPPenrose.FiniteScalarCalculus
public import JSPPenrose.BoundaryDrift

/-!
The intrinsic scalar Laplacian and drift operator agree with their
coordinate expressions for twice continuously differentiable functions.
The boundary differential requires only differentiability of the scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothCoordinateChart

theorem scalar_contDiffAt_two (coordinateChart : SmoothCoordinateChart M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    ContDiffAt ℝ 2 (function ∘ coordinateChart.chart.symm) point := by
  exact ((hsmooth.contMDiffAt (x := coordinateChart.chart.symm point)).comp point
    ((coordinateChart.inverse_smooth.contMDiffAt
      (coordinateChart.chart.open_target.mem_nhds hpoint)).of_le (by simp))).contDiffAt

theorem scalar_secondDerivative_inCoordinates_two (coordinateChart : SmoothCoordinateChart M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (i j : SpatialIndex) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    mvfderiv (I := 𝓡∂ 3)
        (fun other => mvfderiv (I := 𝓡∂ 3) function other (coordinateChart.coordinateVector j other))
        (coordinateChart.chart.symm point) (coordinateChart.coordinateVector i (coordinateChart.chart.symm point)) =
      partialDerivative i (partialDerivative j (function ∘ coordinateChart.chart.symm)) point := by
  have hvector := (coordinateChart.coordinateVector_smoothAt j
    (coordinateChart.chart.map_target hpoint)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hderivative := hsmooth.contMDiffAt.mvfderiv hvector (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  apply coordinateChart.coordinateVector_derivative_of_eq i hpoint
    (hderivative.mdifferentiableAt (by norm_num))
  intro coordinate hcoordinate
  exact coordinateChart.coordinateVector_derivative j hcoordinate (hsmooth.mdifferentiableAt (by norm_num))

theorem hessianTensor_eq_coordinates_two (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (i j : SpatialIndex) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    data.hessianTensor function (coordinateChart.chart.symm point)
        (coordinateChart.coordinateVector i (coordinateChart.chart.symm point))
        (coordinateChart.coordinateVector j (coordinateChart.chart.symm point)) =
      coordinateHessian (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point i j := by
  have hvector := (coordinateChart.coordinateVector_smoothAt j
    (coordinateChart.chart.map_target hpoint)).mdifferentiableAt (by simp)
  rw [data.hessianTensor_apply_of_contMDiffAt_two hsmooth.contMDiffAt hvector,
    coordinateChart.scalar_secondDerivative_inCoordinates_two function hsmooth i j hpoint,
    coordinateChart.connection_coordinate_formula data i j hpoint]
  simp only [map_sum, map_smul, smul_eq_mul, coordinateHessian]
  apply congrArg (fun value => partialDerivative i (partialDerivative j (function ∘ coordinateChart.chart.symm)) point - value)
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateChart.coordinateVector_derivative a hpoint (hsmooth.mdifferentiableAt (by norm_num))]

theorem laplacian_eq_coordinates_two (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    data.laplacian function (coordinateChart.chart.symm point) =
      coordinateLaplacian (coordinateChart.metricInCoordinates data) (function ∘ coordinateChart.chart.symm) point := by
  rw [SmoothInitialData.laplacian, coordinateChart.intrinsicTrace_eq_coordinates data _ hpoint]
  simp only [tensorTrace, tensorComponents, coordinateLaplacian]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← coordinateChart.coordinateVector_in_chart i hpoint,
    ← coordinateChart.coordinateVector_in_chart j hpoint,
    coordinateChart.hessianTensor_eq_coordinates_two data function hsmooth i j hpoint]

theorem scalar_derivative_vectorInCoordinates_of_mdifferentiableAt
    (coordinateChart : SmoothCoordinateChart M) (function : M → ℝ)
    (vector : SpatialVectorField M) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (coordinateChart.chart.symm point)) :
    fderiv ℝ (function ∘ coordinateChart.chart.symm) point
        (coordinateChart.vectorInCoordinates vector point) =
      mvfderiv (I := 𝓡∂ 3) function (coordinateChart.chart.symm point)
        (vector (coordinateChart.chart.symm point)) := by
  have h := mvfderiv_comp_apply point hdifferentiable
    (coordinateChart.chart_differentiable.mdifferentiableAt_symm hpoint)
    (coordinateChart.vectorInCoordinates vector point)
  rw [mvfderiv_eq_fderiv] at h
  change fderiv ℝ (function ∘ coordinateChart.chart.symm) point
      (coordinateChart.vectorInCoordinates vector point) =
    mvfderiv (I := 𝓡∂ 3) function (coordinateChart.chart.symm point)
      (coordinateChart.inverseDifferential point (coordinateChart.vectorInCoordinates vector point)) at h
  rwa [coordinateChart.inverseDifferential_vectorInCoordinates vector hpoint] at h

theorem driftLaplacian_eq_ellipticOperator_two (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) (vector : SpatialVectorField M)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    Elliptic.nondivOperator (coordinatePrincipal (coordinateChart.metricInCoordinates data))
        (fun other => coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) other -
          coordinateChart.vectorInCoordinates vector other) (fun _ => 0)
        (function ∘ coordinateChart.chart.symm) point =
      -data.driftLaplacian vector function (coordinateChart.chart.symm point) := by
  rw [coordinateLaplacian_eq_ellipticOperator _ _ _ _
    (coordinateChart.scalar_contDiffAt_two function hsmooth hpoint),
    ← coordinateChart.laplacian_eq_coordinates_two data function hsmooth hpoint,
    coordinateChart.scalar_derivative_vectorInCoordinates_of_mdifferentiableAt function vector hpoint
      (hsmooth.mdifferentiableAt (by norm_num))]
  simp only [SmoothInitialData.driftLaplacian]
  ring

end SmoothCoordinateChart

namespace BoundaryPoint

theorem hasFDerivWithinAt_scalar_of_mdifferentiableAt (center : BoundaryPoint M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    HasFDerivWithinAt (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (scalarDerivativeWithin center function point) (range (𝓡∂ 3)) point := by
  have hinverse := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) hpoint
  have hcomposition := mvfderiv_comp_mfderivWithin point hfunction hinverse
    ((𝓡∂ 3).uniqueMDiffOn point (extChartAt_target_subset_range center.val hpoint))
  have hdifferentiable := (hfunction.comp_mdifferentiableWithinAt point hinverse).differentiableWithinAt
  have hderivative : fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (range (𝓡∂ 3)) point = scalarDerivativeWithin center function point := by
    rw [mvfderivWithin_eq_fderivWithin] at hcomposition
    exact hcomposition
  rw [← hderivative]
  exact hdifferentiable.hasFDerivWithinAt

theorem driftLaplacian_eq_boundaryOperator_two (center : BoundaryPoint M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) (vector : SpatialVectorField M)
    {point : SpatialPoint} (hpoint : point ∈ (interiorSmoothCoordinateChart center.val).chart.target) :
    Elliptic.nondivOperator (coordinatePrincipal (metricInBoundaryCoordinates center data))
        (fun other => coordinateLaplacianDriftWithin (metricInBoundaryCoordinates center data)
            (extChartAt (𝓡∂ 3) center.val).target other - vectorInBoundaryCoordinates center vector other)
        (fun _ => 0) (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) point =
      -data.driftLaplacian vector function ((extChartAt (𝓡∂ 3) center.val).symm point) := by
  let coordinateChart := interiorSmoothCoordinateChart center.val
  have hneighborhood : (extChartAt (𝓡∂ 3) center.val).target ∈ 𝓝 point := by
    apply mem_of_superset (coordinateChart.chart.open_target.mem_nhds hpoint)
    intro other hother
    apply interior_subset
    simpa only [coordinateChart, interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hother
  have hmetric : metricInBoundaryCoordinates center data =ᶠ[𝓝 point]
      coordinateChart.metricInCoordinates data := by
    filter_upwards [coordinateChart.chart.open_target.mem_nhds hpoint] with other hother
    exact metricInBoundaryCoordinates_eq_interior center data hother
  have hprincipal : coordinatePrincipal (metricInBoundaryCoordinates center data) point =
      coordinatePrincipal (coordinateChart.metricInCoordinates data) point :=
    congrArg (fun matrix => Elliptic.matrixCLM matrix⁻¹) hmetric.eq_of_nhds
  have hdrift : coordinateLaplacianDriftWithin (metricInBoundaryCoordinates center data)
      (extChartAt (𝓡∂ 3) center.val).target point =
      coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) point :=
    (coordinateLaplacianDriftWithin_eq hneighborhood _).trans (coordinateLaplacianDrift_congr hmetric)
  unfold Elliptic.nondivOperator
  dsimp only
  rw [hprincipal, hdrift]
  exact coordinateChart.driftLaplacian_eq_ellipticOperator_two data function hsmooth vector hpoint

end BoundaryPoint

end

end JSPPenrose
