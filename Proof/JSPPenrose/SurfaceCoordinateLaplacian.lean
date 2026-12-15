module

public import JSPPenrose.SurfaceMetricCalculus

/-!
The actual two-dimensional coordinate Laplacian is the divergence of
the inverse metric weighted by the surface area density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

def coordinateChristoffel (metric : MetricField) (point : SurfacePoint)
    (upper first second : Fin 2) : ℝ :=
  (∑ lower, (metric point)⁻¹ upper lower *
    (partialDerivative first (fun other => metric other lower second) point +
      partialDerivative second (fun other => metric other first lower) point -
      partialDerivative lower (fun other => metric other first second) point)) / 2

def coordinateHessian (metric : MetricField) (function : SurfacePoint → ℝ) : MetricField :=
  fun point first second => partialDerivative first (partialDerivative second function) point -
    ∑ upper, coordinateChristoffel metric point upper first second *
      partialDerivative upper function point

def coordinateLaplacian (metric : MetricField) (function : SurfacePoint → ℝ)
    (point : SurfacePoint) : ℝ :=
  ∑ first, ∑ second, (metric point)⁻¹ first second * coordinateHessian metric function point first second

def weightedInverseMetric (metric : MetricField) : MetricField :=
  fun point => Real.sqrt (metric point).det • (metric point)⁻¹

def laplacianFluxVector (metric : MetricField) (function : SurfacePoint → ℝ) :
    SurfacePoint → CartesianSurfacePoint :=
  fun point first => ∑ second, weightedInverseMetric metric point first second *
    partialDerivative second function point

theorem metricPartial_symmetric (metric : MetricField)
    (hsymmetric : ∀ point first second, metric point first second = metric point second first)
    (point : SurfacePoint) (index first second : Fin 2) :
    metricPartial index metric point first second = metricPartial index metric point second first := by
  change partialDerivative index (fun other => metric other first second) point =
    partialDerivative index (fun other => metric other second first) point
  rw [show (fun other => metric other first second) = (fun other => metric other second first)
    from funext (fun other => hsymmetric other first second)]

theorem inverseMetric_divergence_algebra (inverse : MetricMatrix)
    (derivative : Fin 2 → MetricMatrix)
    (hinverse : ∀ first second, inverse first second = inverse second first)
    (hderivative : ∀ index first second,
      derivative index first second = derivative index second first) (index : Fin 2) :
    (∑ first, (((∑ row, ∑ column, inverse column row * derivative first row column) / 2) *
      inverse first index -
        (∑ row, ∑ column, inverse first row * derivative first row column * inverse column index))) =
      -(∑ first, ∑ second, inverse first second *
        ((∑ lower, inverse index lower *
          (derivative first lower second + derivative second first lower - derivative lower first second)) / 2)) := by
  have hinverse10 := hinverse 1 0
  have hderivative10 (first : Fin 2) := hderivative first 1 0
  fin_cases index
  all_goals
    simp only [Fin.sum_univ_succ]
    norm_num
    simp only [hinverse10, hderivative10]
    ring

theorem weightedInverseMetric_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : 0 < (metric point).det) :
    ContDiffAt ℝ ∞ (weightedInverseMetric metric) point := by
  have hentry (row column : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    (entryMap row column).contDiff.contDiffAt.comp point hmetric
  exact ((det_contDiffAt hentry).sqrt hdet.ne').smul (inverse_contDiffAt hmetric hdet.ne')

theorem partialDerivative_inverse_entry {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (index first second : Fin 2) :
    partialDerivative index (fun other => (metric other)⁻¹ first second) point =
      -(∑ row, ∑ column, (metric point)⁻¹ first row *
        partialDerivative index (fun other => metric other row column) point *
          (metric point)⁻¹ column second) := by
  have h := congrArg (fun matrix : MetricMatrix => matrix first second)
    (metricPartial_inverse hmetric hdet index)
  simp only [metricPartial, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  exact h

theorem weightedInverseMetric_divergence {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first)
    (index : Fin 2) :
    (∑ first, partialDerivative first (fun other => weightedInverseMetric metric other first index) point) =
      -Real.sqrt (metric point).det *
        ∑ first, ∑ second, (metric point)⁻¹ first second *
          coordinateChristoffel metric point index first second := by
  let inverse := (metric point)⁻¹
  let derivative := fun index => metricPartial index metric point
  have hsymmetry : (metric point).IsSymm := by
    ext first second
    exact hsymmetric point second first
  have hinverse (first second : Fin 2) : inverse first second = inverse second first :=
    congrArg (fun matrix : MetricMatrix => matrix second first) hsymmetry.inv
  have hderivative (index first second : Fin 2) :
      derivative index first second = derivative index second first :=
    metricPartial_symmetric metric hsymmetric point index first second
  have hinverseSmooth := inverse_contDiffAt hmetric hdet.ne'
  have hentrySmooth (first second : Fin 2) :
      DifferentiableAt ℝ (fun other => (metric other)⁻¹ first second) point :=
    ((entryMap first second).contDiff.contDiffAt.comp point hinverseSmooth).differentiableAt (by simp)
  have hmetricEntry (first second : Fin 2) :
      ContDiffAt ℝ ∞ (fun other => metric other first second) point :=
    (entryMap first second).contDiff.contDiffAt.comp point hmetric
  have hdensity := ((det_contDiffAt hmetricEntry).sqrt hdet.ne').differentiableAt (by simp)
  have hentry (first : Fin 2) :
      partialDerivative first (fun other => weightedInverseMetric metric other first index) point =
        Real.sqrt (metric point).det *
          (((∑ row, ∑ column, inverse column row * derivative first row column) / 2) *
            inverse first index -
              (∑ row, ∑ column, inverse first row * derivative first row column * inverse column index)) := by
    change partialDerivative first (fun other => Real.sqrt (metric other).det *
      (metric other)⁻¹ first index) point = _
    rw [partialDerivative_mul hdensity (hentrySmooth first index),
      partialDerivative_sqrt_det hmetric hdet,
      partialDerivative_inverse_entry hmetric hdet.ne']
    dsimp only [inverse, derivative, metricPartial]
    ring
  simp_rw [hentry]
  rw [← Finset.mul_sum, inverseMetric_divergence_algebra inverse derivative hinverse hderivative index]
  simp only [inverse, derivative, metricPartial, coordinateChristoffel]
  ring

theorem laplacianFluxVector_contDiffAt_one {metric : MetricField} {function : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ 2 function point) (hdet : 0 < (metric point).det) :
    ContDiffAt ℝ 1 (laplacianFluxVector metric function) point := by
  have hweighted := (weightedInverseMetric_contDiffAt hmetric hdet).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  apply contDiffAt_pi.mpr
  intro first
  apply ContDiffAt.sum
  intro second _
  exact ((entryMap first second).contDiff.contDiffAt.comp point hweighted).mul
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

theorem divergence_laplacianFlux {metric : MetricField} {function : SurfacePoint → ℝ}
    {point : SurfacePoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hfunction : ContDiffAt ℝ 2 function point) (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    divergence (laplacianFluxVector metric function) point =
      Real.sqrt (metric point).det * coordinateLaplacian metric function point := by
  have hweighted := weightedInverseMetric_contDiffAt hmetric hdet
  have hcoefficient (first second : Fin 2) :
      DifferentiableAt ℝ (fun other => weightedInverseMetric metric other first second) point :=
    ((entryMap first second).contDiff.contDiffAt.comp point hweighted).differentiableAt (by simp)
  have hpartial (second : Fin 2) : DifferentiableAt ℝ (partialDerivative second function) point :=
    ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hflux := (laplacianFluxVector_contDiffAt_one hmetric hfunction hdet).differentiableAt (by norm_num)
  have hderivative (first : Fin 2) :
      partialDerivative first (fun other => laplacianFluxVector metric function other first) point =
        ∑ second, (partialDerivative first (fun other => weightedInverseMetric metric other first second) point *
          partialDerivative second function point + weightedInverseMetric metric point first second *
            partialDerivative first (partialDerivative second function) point) := by
    unfold laplacianFluxVector
    rw [partialDerivative_sum Finset.univ
      (functions := fun (second : Fin 2) (other : SurfacePoint) =>
        weightedInverseMetric metric other first second * partialDerivative second function other)
      (fun second _ => by
        simpa only [Pi.mul_apply] using!
          (hcoefficient first second).mul (hpartial second)) first]
    apply Finset.sum_congr rfl
    intro second _
    exact partialDerivative_mul (hcoefficient first second) (hpartial second) first
  have hdivergence : divergence (laplacianFluxVector metric function) point =
      ∑ first, partialDerivative first (fun other => laplacianFluxVector metric function other first) point := by
    unfold divergence partialDerivative
    apply Finset.sum_congr rfl
    intro first _
    rw [fderiv_apply hflux first]
    rfl
  rw [hdivergence]
  simp_rw [hderivative]
  simp only [Finset.sum_add_distrib]
  have hfirst : (∑ first, ∑ second,
      partialDerivative first (fun other => weightedInverseMetric metric other first second) point *
        partialDerivative second function point) =
      -Real.sqrt (metric point).det *
        ∑ first, ∑ second, (metric point)⁻¹ first second *
          (∑ upper, coordinateChristoffel metric point upper first second *
            partialDerivative upper function point) := by
    calc
      _ = ∑ second, (∑ first,
          partialDerivative first (fun other => weightedInverseMetric metric other first second) point) *
            partialDerivative second function point := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = -Real.sqrt (metric point).det *
          (∑ upper, ∑ first, ∑ second, (metric point)⁻¹ first second *
            (coordinateChristoffel metric point upper first second * partialDerivative upper function point)) := by
        simp_rw [weightedInverseMetric_divergence hmetric hdet hsymmetric]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro second _
        simp only [Finset.mul_sum]
  have hsecond : (∑ first, ∑ second, weightedInverseMetric metric point first second *
      partialDerivative first (partialDerivative second function) point) =
      Real.sqrt (metric point).det *
        ∑ first, ∑ second, (metric point)⁻¹ first second *
          partialDerivative first (partialDerivative second function) point := by
    simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hfirst, hsecond]
  simp only [coordinateLaplacian, coordinateHessian, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem integral_coordinate_laplacian_test
    (metric : MetricField) (function test : SurfacePoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, ContDiffAt ℝ ∞ metric point)
    (hfunction : ∀ point ∈ tsupport test, ContDiffAt ℝ 2 function point)
    (hdet : ∀ point ∈ tsupport test, 0 < (metric point).det)
    (hsymmetric : ∀ point first second, metric point first second = metric point second first) :
    (∫ point, (∑ index, partialDerivative index test point * laplacianFluxVector metric function point index) +
      test point * Real.sqrt (metric point).det * coordinateLaplacian metric function point) = 0 := by
  have hflux (point : SurfacePoint) (hpoint : point ∈ tsupport test) :
      ContDiffAt ℝ 1 (laplacianFluxVector metric function) point :=
    laplacianFluxVector_contDiffAt_one (hmetric point hpoint) (hfunction point hpoint) (hdet point hpoint)
  have hidentity := integral_integrationByParts_of_support htest hflux hsupport
  have hequal (point : SurfacePoint) :
      (∑ index, partialDerivative index test point * laplacianFluxVector metric function point index) +
        test point * divergence (laplacianFluxVector metric function) point =
      (∑ index, partialDerivative index test point * laplacianFluxVector metric function point index) +
        test point * Real.sqrt (metric point).det * coordinateLaplacian metric function point := by
    by_cases hpoint : point ∈ tsupport test
    · rw [divergence_laplacianFlux (hmetric point hpoint) (hfunction point hpoint)
        (hdet point hpoint) hsymmetric]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hpoint]
      ring
  exact (MeasureTheory.integral_congr_ae (Eventually.of_forall hequal)).symm.trans hidentity

end

end JSPPenrose.SurfaceCalculus
