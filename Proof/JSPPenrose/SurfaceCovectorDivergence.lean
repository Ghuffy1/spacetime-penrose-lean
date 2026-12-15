module

public import JSPPenrose.SurfaceCoordinateLaplacian

/-!
The two-dimensional divergence of a covector raised by the metric,
with the actual square-root metric determinant density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

def covectorDivergence (metric : MetricField) (covector : SurfacePoint → CartesianSurfacePoint)
    (point : SurfacePoint) : ℝ :=
  ∑ first, ∑ second, (metric point)⁻¹ first second *
    (partialDerivative first (fun other => covector other second) point -
      ∑ upper, coordinateChristoffel metric point upper first second * covector point upper)

def covectorFlux (metric : MetricField) (covector : SurfacePoint → CartesianSurfacePoint) :
    SurfacePoint → CartesianSurfacePoint :=
  fun point first => ∑ second, weightedInverseMetric metric point first second * covector point second

theorem covectorFlux_contDiffAt_one {metric : MetricField}
    {covector : SurfacePoint → CartesianSurfacePoint} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hcovector : ContDiffAt ℝ 1 covector point)
    (hdet : 0 < (metric point).det) :
    ContDiffAt ℝ 1 (covectorFlux metric covector) point := by
  have hweighted := (weightedInverseMetric_contDiffAt hmetric hdet).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  apply contDiffAt_pi.mpr
  intro first
  apply ContDiffAt.sum
  intro second _
  exact ((entryMap first second).contDiff.contDiffAt.comp point hweighted).mul
    ((contDiffAt_pi.mp hcovector) second)

theorem divergence_covectorFlux {metric : MetricField}
    {covector : SurfacePoint → CartesianSurfacePoint} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hcovector : ContDiffAt ℝ 1 covector point)
    (hdet : 0 < (metric point).det)
    (hsymmetric : ∀ other first second, metric other first second = metric other second first) :
    divergence (covectorFlux metric covector) point =
      Real.sqrt (metric point).det * covectorDivergence metric covector point := by
  have hweighted := weightedInverseMetric_contDiffAt hmetric hdet
  have hcoefficient (first second : Fin 2) :
      DifferentiableAt ℝ (fun other => weightedInverseMetric metric other first second) point :=
    ((entryMap first second).contDiff.contDiffAt.comp point hweighted).differentiableAt (by simp)
  have hcomponent (second : Fin 2) :
      DifferentiableAt ℝ (fun other => covector other second) point :=
    ((contDiffAt_pi.mp hcovector) second).differentiableAt one_ne_zero
  have hflux := (covectorFlux_contDiffAt_one hmetric hcovector hdet).differentiableAt one_ne_zero
  have hderivative (first : Fin 2) :
      partialDerivative first (fun other => covectorFlux metric covector other first) point =
        ∑ second, (partialDerivative first (fun other => weightedInverseMetric metric other first second) point *
          covector point second + weightedInverseMetric metric point first second *
            partialDerivative first (fun other => covector other second) point) := by
    unfold covectorFlux
    rw [partialDerivative_sum Finset.univ
      (functions := fun (second : Fin 2) (other : SurfacePoint) =>
        weightedInverseMetric metric other first second * covector other second)
      (fun second _ => by
        simpa only [Pi.mul_apply] using!
          (hcoefficient first second).mul (hcomponent second)) first]
    apply Finset.sum_congr rfl
    intro second _
    exact partialDerivative_mul (hcoefficient first second) (hcomponent second) first
  have hdivergence : divergence (covectorFlux metric covector) point =
      ∑ first, partialDerivative first (fun other => covectorFlux metric covector other first) point := by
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
        covector point second) =
      -Real.sqrt (metric point).det * ∑ first, ∑ second, (metric point)⁻¹ first second *
        (∑ upper, coordinateChristoffel metric point upper first second * covector point upper) := by
    calc
      _ = ∑ second, (∑ first,
          partialDerivative first (fun other => weightedInverseMetric metric other first second) point) *
            covector point second := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = -Real.sqrt (metric point).det *
          (∑ upper, ∑ first, ∑ second, (metric point)⁻¹ first second *
            (coordinateChristoffel metric point upper first second * covector point upper)) := by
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
      partialDerivative first (fun other => covector other second) point) =
      Real.sqrt (metric point).det * ∑ first, ∑ second, (metric point)⁻¹ first second *
        partialDerivative first (fun other => covector other second) point := by
    simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hfirst, hsecond]
  simp only [covectorDivergence, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

end

end JSPPenrose.SurfaceCalculus
