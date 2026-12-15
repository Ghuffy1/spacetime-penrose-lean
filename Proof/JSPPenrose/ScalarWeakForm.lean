module

public import JSPPenrose.LaplacianDivergence
public import JSPPenrose.CompactDivergence
public import JSPPenrose.InteriorEllipticChart
public import JSPPenrose.LocalHessianDerivativeLimit

/-!
Compactly supported coordinate test functions give the weak divergence-form
identity for the scalar Laplacian and its regularized equation. The test
support can lie inside any smooth interior chart of the original manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem laplacianFluxVector_contDiffAt_one {metric : TensorField} {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ 2 function point) (hdet : 0 < (metric point).det) :
    ContDiffAt ℝ 1 (laplacianFluxVector metric function) point := by
  have hweighted := (weightedInverseMetric_contDiffAt hmetric hdet).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  exact ((tensorEntryMap i j).contDiff.contDiffAt.comp point hweighted).mul
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

theorem spatialDivergence_laplacianFlux_two {metric : TensorField} {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ 2 function point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ x i j, metric x i j = metric x j i) :
    spatialDivergence (laplacianFluxVector metric function) point =
      Real.sqrt (metric point).det * coordinateLaplacian metric function point := by
  have hweighted := weightedInverseMetric_contDiffAt hmetric hdet
  have hcoefficient (i j : SpatialIndex) :
      DifferentiableAt ℝ (fun x => weightedInverseMetric metric x i j) point :=
    ((tensorEntryMap i j).contDiff.contDiffAt.comp point hweighted).differentiableAt (by simp)
  have hpartial (j : SpatialIndex) : DifferentiableAt ℝ (partialDerivative j function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hflux := (laplacianFluxVector_contDiffAt_one hmetric hfunction hdet).differentiableAt (by norm_num)
  have hderivative (i : SpatialIndex) :
      partialDerivative i (fun x => laplacianFluxVector metric function x i) point =
        ∑ j, (partialDerivative i (fun x => weightedInverseMetric metric x i j) point *
            partialDerivative j function point +
          weightedInverseMetric metric point i j * partialDerivative i (partialDerivative j function) point) := by
    unfold laplacianFluxVector
    rw [partialDerivative_sum (f := fun j x =>
      weightedInverseMetric metric x i j * partialDerivative j function x) Finset.univ
        (fun j _ => (hcoefficient i j).mul (hpartial j)) i]
    apply Finset.sum_congr rfl
    intro j _
    exact partialDerivative_mul (hcoefficient i j) (hpartial j) i
  have hfirst :
      (∑ i, ∑ j, partialDerivative i (fun x => weightedInverseMetric metric x i j) point *
          partialDerivative j function point) =
        -Real.sqrt (metric point).det *
          (∑ a, ∑ b, (metric point)⁻¹ a b *
            (∑ j, coordinateChristoffel metric point j a b * partialDerivative j function point)) := by
    calc
      _ = ∑ j, (∑ i, partialDerivative i (fun x => weightedInverseMetric metric x i j) point) *
          partialDerivative j function point := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = -Real.sqrt (metric point).det *
          (∑ j, ∑ a, ∑ b, (metric point)⁻¹ a b *
            (coordinateChristoffel metric point j a b * partialDerivative j function point)) := by
        simp_rw [weightedInverseMetric_divergence hmetric hdet hsymmetric]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        simp only [Finset.mul_sum]
  have hsecond :
      (∑ i, ∑ j, weightedInverseMetric metric point i j *
          partialDerivative i (partialDerivative j function) point) =
        Real.sqrt (metric point).det *
          (∑ i, ∑ j, (metric point)⁻¹ i j * partialDerivative i (partialDerivative j function) point) := by
    simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [spatialDivergence_eq_sum_partial hflux]
  simp_rw [hderivative]
  simp only [Finset.sum_add_distrib]
  rw [hfirst, hsecond]
  simp only [coordinateLaplacian, tensorTrace, coordinateHessian, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem integral_coordinate_laplacian_test
    (metric : TensorField) (function test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, ContDiffAt ℝ ∞ metric point)
    (hfunction : ∀ point ∈ tsupport test, ContDiffAt ℝ 2 function point)
    (hdet : ∀ point ∈ tsupport test, 0 < (metric point).det)
    (hsymmetric : ∀ point i j, metric point i j = metric point j i) :
    (∫ point, (∑ i, partialDerivative i test point * laplacianFluxVector metric function point i) +
      test point * Real.sqrt (metric point).det * coordinateLaplacian metric function point) = 0 := by
  have hflux (point : SpatialPoint) (hpoint : point ∈ tsupport test) :
      ContDiffAt ℝ 1 (laplacianFluxVector metric function) point :=
    (laplacianFluxVector_contDiffAt_one (hmetric point hpoint) (hfunction point hpoint)
      (hdet point hpoint))
  have hidentity := integral_spatial_integrationByParts_of_support htest hflux hsupport
  have hequal (point : SpatialPoint) :
      (∑ i, partialDerivative i test point * laplacianFluxVector metric function point i) +
          test point * spatialDivergence (laplacianFluxVector metric function) point =
        (∑ i, partialDerivative i test point * laplacianFluxVector metric function point i) +
          test point * Real.sqrt (metric point).det * coordinateLaplacian metric function point := by
    by_cases hpoint : point ∈ tsupport test
    · rw [spatialDivergence_laplacianFlux_two (hmetric point hpoint) (hfunction point hpoint)
        (hdet point hpoint) hsymmetric]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint]
      ring
  have hintegral := integral_congr_ae (μ := volume) (Eventually.of_forall hequal)
  exact hintegral.symm.trans hidentity

theorem integral_coordinate_equation_test
    (metric : TensorField) (function source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, ContDiffAt ℝ ∞ metric point)
    (hfunction : ∀ point ∈ tsupport test, ContDiffAt ℝ 2 function point)
    (hdet : ∀ point ∈ tsupport test, 0 < (metric point).det)
    (hsymmetric : ∀ point i j, metric point i j = metric point j i)
    (hequation : ∀ point ∈ tsupport test, -coordinateLaplacian metric function point = source point) :
    (∫ point, (∑ i, partialDerivative i test point * laplacianFluxVector metric function point i) -
      test point * Real.sqrt (metric point).det * source point) = 0 := by
  have hidentity := integral_coordinate_laplacian_test metric function test htest hsupport
    hmetric hfunction hdet hsymmetric
  have hequal (point : SpatialPoint) :
      (∑ i, partialDerivative i test point * laplacianFluxVector metric function point i) +
          test point * Real.sqrt (metric point).det * coordinateLaplacian metric function point =
        (∑ i, partialDerivative i test point * laplacianFluxVector metric function point i) -
          test point * Real.sqrt (metric point).det * source point := by
    by_cases hpoint : point ∈ tsupport test
    · have h := hequation point hpoint
      rw [show coordinateLaplacian metric function point = -source point by linarith]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint]
      ring
  exact (integral_congr_ae (Eventually.of_forall hequal)).symm.trans hidentity

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem laplacian_eq_coordinates_of_contMDiffAt_two
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point)) :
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
    coordinateChart.hessianTensor_eq_coordinates_of_contMDiffAt_two data function i j hpoint hsmooth]

theorem integral_regularized_scalar_equation_test
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function coefficient regularizer forcing : M → ℝ)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ 1 test)
    (hsupport : HasCompactSupport test) (htarget : tsupport test ⊆ coordinateChart.chart.target)
    (hfunction : ∀ point ∈ tsupport test,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (coordinateChart.chart.symm point))
    (hequation : ∀ point ∈ tsupport test,
      -data.laplacian function (coordinateChart.chart.symm point) =
        data.regularizedLaplacianSource function coefficient regularizer forcing
          (coordinateChart.chart.symm point)) :
    (∫ point, (∑ i, partialDerivative i test point *
      laplacianFluxVector (coordinateChart.metricInCoordinates data)
        (function ∘ coordinateChart.chart.symm) point i) -
      test point * Real.sqrt ((coordinateChart.metricInCoordinates data point).det) *
        data.regularizedLaplacianSource function coefficient regularizer forcing
          (coordinateChart.chart.symm point)) = 0 := by
  apply integral_coordinate_equation_test (coordinateChart.metricInCoordinates data)
    (function ∘ coordinateChart.chart.symm)
    (data.regularizedLaplacianSource function coefficient regularizer forcing ∘ coordinateChart.chart.symm)
    test htest hsupport
  · exact fun point hpoint => coordinateChart.metricInCoordinates_contDiffAt data (htarget hpoint)
  · exact fun point hpoint => coordinateChart.scalar_contDiffAt_of_contMDiffAt_two
      function (htarget hpoint) (hfunction point hpoint)
  · exact fun point hpoint => (coordinateChart.metricInCoordinates_posDef data (htarget hpoint)).det_pos
  · exact coordinateChart.metricInCoordinates_symmetric data
  · intro point hpoint
    rw [← coordinateChart.laplacian_eq_coordinates_of_contMDiffAt_two data function
      (htarget hpoint) (hfunction point hpoint)]
    exact hequation point hpoint

end SmoothCoordinateChart

end

end JSPPenrose
