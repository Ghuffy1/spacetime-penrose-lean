module

public import JSPPenrose.HalfSpaceBoundaryFlux
public import JSPPenrose.BoundarySurfaceDensity
public import JSPPenrose.ScalarSurfaceFluxBound

/-!
The physical boundary chart gives a local Green formula with its
coordinate face integral. The face integrand is the actual outward
normal derivative multiplied by the tangential metric density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance physicalBoundaryGreenMeasurableSpace : MeasurableSpace M := borel M
local instance physicalBoundaryGreenBorelSpace : BorelSpace M := ⟨rfl⟩

theorem scalarFlux_eq_density_times_gradient_coordinates
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) (index : SpatialIndex) :
    scalarFlux center data function point index =
      Real.sqrt (metricInBoundaryCoordinates center data point).det *
        vectorInBoundaryCoordinates center (data.gradient function) point index := by
  have hderivative := scalarDerivativeWithin_eq_fderivWithin center function hpoint hfunction
    (Subset.rfl : range (𝓡∂ 3) ⊆ range (𝓡∂ 3))
    ((𝓡∂ 3).uniqueDiffOn point (extChartAt_target_subset_range center.val hpoint))
  rw [gradient_coordinates center data function hpoint index]
  simp only [scalarFlux, laplacianFluxVectorWithin, weightedInverseMetric,
    partialDerivativeWithin, ← hderivative, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem coordinate_test_flux_pairing
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    (test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    (∑ index, partialDerivative index test point * scalarFlux center data function point index) =
      Real.sqrt (metricInBoundaryCoordinates center data point).det *
        fderiv ℝ test point (vectorInBoundaryCoordinates center (data.gradient function) point) := by
  have hexpand (vector : SpatialPoint) : vector = ∑ index, vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  have hlinear : fderiv ℝ test point
      (vectorInBoundaryCoordinates center (data.gradient function) point) =
        ∑ index, vectorInBoundaryCoordinates center (data.gradient function) point index *
          partialDerivative index test point := by
    conv_lhs => rw [hexpand (vectorInBoundaryCoordinates center (data.gradient function) point)]
    simp only [map_sum, map_smul, smul_eq_mul, partialDerivative]
  rw [hlinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [scalarFlux_eq_density_times_gradient_coordinates center data function hpoint hfunction index]
  ring

theorem coordinate_test_flux_pairing_intrinsic
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    (test : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) (htest : DifferentiableAt ℝ test point) :
    (∑ index, partialDerivative index test point * scalarFlux center data function point index) =
      Real.sqrt (metricInBoundaryCoordinates center data point).det *
        mvfderiv (I := 𝓡∂ 3) (test ∘ (extChartAt (𝓡∂ 3) center.val))
          ((extChartAt (𝓡∂ 3) center.val).symm point)
          (data.gradient function ((extChartAt (𝓡∂ 3) center.val).symm point)) := by
  have hsource : (extChartAt (𝓡∂ 3) center.val).symm point ∈
      (chartAt (EuclideanHalfSpace 3) center.val).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 3) center.val).map_target hpoint
  have htestAt := htest.mdifferentiableAt
  rw [← (extChartAt (𝓡∂ 3) center.val).right_inv hpoint] at htestAt
  have hchain := mvfderiv_comp_apply
    ((extChartAt (𝓡∂ 3) center.val).symm point) htestAt
    ((contMDiffAt_extChartAt' (n := ∞) hsource).mdifferentiableAt (by simp))
    (data.gradient function ((extChartAt (𝓡∂ 3) center.val).symm point))
  rw [mvfderiv_eq_fderiv, (extChartAt (𝓡∂ 3) center.val).right_inv hpoint] at hchain
  change mvfderiv (I := 𝓡∂ 3) (test ∘ (extChartAt (𝓡∂ 3) center.val))
      ((extChartAt (𝓡∂ 3) center.val).symm point)
      (data.gradient function ((extChartAt (𝓡∂ 3) center.val).symm point)) =
    fderiv ℝ test point (vectorInBoundaryCoordinates center (data.gradient function) point) at hchain
  rw [coordinate_test_flux_pairing center data function test hpoint hfunction, hchain]

theorem scalarFlux_outward_face
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hzero : point 0 = 0)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    -scalarFlux center data function point 0 =
      Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data point)).det *
        data.originalBoundaryOutwardFluxDensity function
          ((extChartAt (𝓡∂ 3) center.val).symm point) := by
  let boundaryPoint : BoundaryPoint M :=
    ⟨(extChartAt (𝓡∂ 3) center.val).symm point,
      inverse_coordinate_mem_boundary center hpoint hzero⟩
  have hsource : boundaryPoint.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
    simpa only [boundaryPoint, extChartAt_source] using
      (extChartAt (𝓡∂ 3) center.val).map_target hpoint
  have hround : (extChartAt (𝓡∂ 3) center.val) boundaryPoint.val = point :=
    (extChartAt (𝓡∂ 3) center.val).right_inv hpoint
  have hnormal := scalarFlux_normal center data function boundaryPoint hsource hfunction
  have hdensity := scalarFluxNormalFactor_eq_tangentialDensity center data boundaryPoint hsource
  rw [hround] at hnormal hdensity
  change -scalarFlux center data function point 0 =
    Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data point)).det *
      data.originalBoundaryOutwardFluxDensity function boundaryPoint.val
  rw [SmoothInitialData.originalBoundaryOutwardFluxDensity, dif_pos boundaryPoint.property,
    hnormal, hdensity]
  ring

theorem integral_scalar_laplacian_test_with_face
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htarget : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) :
    Integrable (fun coordinate : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
          data.originalBoundaryOutwardFluxDensity function
            ((extChartAt (𝓡∂ 3) center.val).symm
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)))) volume ∧
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point * scalarFlux center data function point index) +
        test point * (Real.sqrt (metricInBoundaryCoordinates center data point).det *
          data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point)))
      {point : SpatialPoint | 0 < point 0} volume ∧
    (∫ point in {point : SpatialPoint | 0 < point 0},
      (∑ index, partialDerivative index test point * scalarFlux center data function point index) +
        test point * (Real.sqrt (metricInBoundaryCoordinates center data point).det *
          data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point))) =
      ∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            data.originalBoundaryOutwardFluxDensity function
              ((extChartAt (𝓡∂ 3) center.val).symm
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))) := by
  let source : SpatialPoint → ℝ := fun point =>
    -(Real.sqrt (metricInBoundaryCoordinates center data point).det *
      data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point))
  obtain ⟨hface, hbulk, hidentity⟩ := HalfSpaceClassicalWeakForm.spatial_test_defect_eq_boundary_flux 0
    (scalarFlux center data function) source test htest hsupport
    (fun point hpoint hnonnegative => by
      simpa only [range_modelWithCornersEuclideanHalfSpace] using
        scalarFlux_contDiffWithinAt_one center data function
          (htarget point hpoint hnonnegative) (hfunction _))
    (fun point hpoint hpositive => by
      rw [spatialDivergence_scalarFlux center data function
        (htarget point hpoint hpositive.le) hpositive (hfunction _)]
      simp only [source, neg_neg])
  have hfaceEq (coordinate : Fin 2 → ℝ) :
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
          data.originalBoundaryOutwardFluxDensity function
            ((extChartAt (𝓡∂ 3) center.val).symm
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))) =
        -(test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          scalarFlux center data function (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0) := by
    by_cases hpoint : HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate ∈ tsupport test
    · have hzero := HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal 0 coordinate
      have hnormal := scalarFlux_outward_face center data function
        (htarget _ hpoint hzero.ge) hzero ((hfunction _).mdifferentiableAt (by simp))
      rw [← hnormal]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint, zero_mul, zero_mul, neg_zero]
  have hfaceIntegrable := hface.neg.congr (Filter.Eventually.of_forall fun coordinate => (hfaceEq coordinate).symm)
  have hfaceIntegral :
      (∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (metricInBoundaryCoordinates center data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            data.originalBoundaryOutwardFluxDensity function
              ((extChartAt (𝓡∂ 3) center.val).symm
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)))) =
      -(∫ coordinate : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          scalarFlux center data function (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0) := by
    simpa only [integral_neg] using integral_congr_ae (Filter.Eventually.of_forall hfaceEq)
  refine ⟨hfaceIntegrable, ?_, ?_⟩
  · simpa only [source, mul_neg, sub_neg_eq_add] using hbulk
  · rw [hfaceIntegral]
    simpa only [source, mul_neg, sub_neg_eq_add] using hidentity

end

end JSPPenrose.BoundaryPoint
