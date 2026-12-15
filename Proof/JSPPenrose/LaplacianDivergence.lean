module

public import JSPPenrose.MetricDensityDerivative
public import JSPPenrose.MetricDivergenceAlgebra

/-!
The density-weighted inverse metric and gradient provide the ordinary
coordinate divergence representing the metric Laplacian.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

def weightedInverseMetric (metric : TensorField) : TensorField :=
  fun point => Real.sqrt (metric point).det • (metric point)⁻¹

def laplacianFluxVector (metric : TensorField) (function : SpatialPoint → ℝ) : SpatialPoint → CartesianPoint :=
  fun point i => ∑ j, weightedInverseMetric metric point i j * partialDerivative j function point

theorem weightedInverseMetric_contDiffAt {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : 0 < (metric point).det) :
    ContDiffAt ℝ ∞ (weightedInverseMetric metric) point := by
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun x => metric x i j) point :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp point hmetric
  exact ((contDiffAt_tensor_det hentry).sqrt hdet.ne').smul (contDiffAt_tensor_inverse hmetric hdet.ne')

theorem partialDerivative_inverse_entry {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (index a b : SpatialIndex) :
    partialDerivative index (fun x => (metric x)⁻¹ a b) point =
      -(∑ c, ∑ d, (metric point)⁻¹ a c * partialDerivative index (fun x => metric x c d) point * (metric point)⁻¹ d b) := by
  have h := congrArg (fun tensor : CovariantTensor => tensor a b)
    (tensorPartialDerivative_inverse hmetric hdet index)
  simp only [tensorPartialDerivative, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  exact h

theorem weightedInverseMetric_divergence {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ x i j, metric x i j = metric x j i) (index : SpatialIndex) :
    (∑ i, partialDerivative i (fun x => weightedInverseMetric metric x i index) point) =
      -Real.sqrt (metric point).det *
        ∑ a, ∑ b, (metric point)⁻¹ a b * coordinateChristoffel metric point index a b := by
  let inverse := (metric point)⁻¹
  let derivative := fun i => tensorPartialDerivative i metric point
  have hsymm : (metric point).IsSymm := by
    ext i j
    exact hsymmetric point j i
  have hinverse (i j : SpatialIndex) : inverse i j = inverse j i := by
    exact congrArg (fun matrix : CovariantTensor => matrix j i) hsymm.inv
  have hderivative (i a b : SpatialIndex) : derivative i a b = derivative i b a :=
    tensorPartialDerivative_symmetric hsymmetric point i a b
  have hinverseSmooth := contDiffAt_tensor_inverse hmetric hdet.ne'
  have hentrySmooth (i j : SpatialIndex) :
      DifferentiableAt ℝ (fun x => (metric x)⁻¹ i j) point :=
    ((tensorEntryMap i j).contDiff.contDiffAt.comp point hinverseSmooth).differentiableAt (by simp)
  have hmetricEntry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun x => metric x i j) point :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp point hmetric
  have hdensity := ((contDiffAt_tensor_det hmetricEntry).sqrt hdet.ne').differentiableAt (by simp)
  have hentry (i : SpatialIndex) :
      partialDerivative i (fun x => weightedInverseMetric metric x i index) point =
        Real.sqrt (metric point).det *
          (((∑ a, ∑ b, inverse b a * derivative i a b) / 2) * inverse i index -
            (∑ a, ∑ b, inverse i a * derivative i a b * inverse b index)) := by
    change partialDerivative i (fun x => Real.sqrt (metric x).det * (metric x)⁻¹ i index) point = _
    rw [partialDerivative_mul hdensity (hentrySmooth i index), partialDerivative_sqrt_metricDet hmetric hdet,
      partialDerivative_inverse_entry hmetric hdet.ne']
    dsimp only [inverse, derivative, tensorPartialDerivative]
    ring
  simp_rw [hentry]
  rw [← Finset.mul_sum, inverseMetric_divergence_algebra inverse derivative hinverse hderivative index]
  simp only [inverse, derivative, tensorPartialDerivative, coordinateChristoffel]
  ring

theorem laplacianFluxVector_eq (metric : TensorField) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) :
    laplacianFluxVector metric function point index =
      Real.sqrt (metric point).det * coordinateGradient metric function point index := by
  simp only [laplacianFluxVector, weightedInverseMetric, coordinateGradient,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem laplacianFluxVector_contDiffAt {metric : TensorField} {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ ∞ function point) (hdet : 0 < (metric point).det) :
    ContDiffAt ℝ ∞ (laplacianFluxVector metric function) point := by
  have hweighted := weightedInverseMetric_contDiffAt hmetric hdet
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  exact ((tensorEntryMap i j).contDiff.contDiffAt.comp point hweighted).mul
    ((hfunction.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem spatialDivergence_eq_sum_partial {field : SpatialPoint → CartesianPoint} {point : SpatialPoint}
    (hfield : DifferentiableAt ℝ field point) :
    spatialDivergence field point = ∑ i, partialDerivative i (fun x => field x i) point := by
  unfold spatialDivergence partialDerivative
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_apply hfield i]
  rfl

theorem spatialDivergence_laplacianFlux {metric : TensorField} {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ ∞ function point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ x i j, metric x i j = metric x j i) :
    spatialDivergence (laplacianFluxVector metric function) point =
      Real.sqrt (metric point).det * coordinateLaplacian metric function point := by
  have hweighted := weightedInverseMetric_contDiffAt hmetric hdet
  have hcoefficient (i j : SpatialIndex) :
      DifferentiableAt ℝ (fun x => weightedInverseMetric metric x i j) point :=
    ((tensorEntryMap i j).contDiff.contDiffAt.comp point hweighted).differentiableAt (by simp)
  have hpartial (j : SpatialIndex) : DifferentiableAt ℝ (partialDerivative j function) point :=
    ((hfunction.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hflux := (laplacianFluxVector_contDiffAt hmetric hfunction hdet).differentiableAt (by simp)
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

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem laplacianFlux_divergence (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    spatialDivergence (laplacianFluxVector (endChart.metricInCoordinates data)
        (function ∘ endChart.chart.symm)) point =
      endChart.volumeDensity data point * data.laplacian function (endChart.chart.symm point) := by
  have h := spatialDivergence_laplacianFlux (function := function ∘ endChart.chart.symm)
    (endChart.metricInCoordinates_contDiffAt data hpoint)
    (endChart.scalarInCoordinates_contDiffAt function hsmooth hpoint)
    (endChart.metricInCoordinates_posDef data hpoint).det_pos
    (endChart.metricInCoordinates_symmetric data)
  rw [← endChart.laplacian_eq_coordinates data function hsmooth hpoint] at h
  exact h

end AsymptoticEnd

end

end JSPPenrose
