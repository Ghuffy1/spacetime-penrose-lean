module

public import JSPPenrose.CoordinateLaplacian

/-!
Differentiation of the three-dimensional metric determinant and its
positive square-root density, with the inverse metric kept explicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem partialDerivative_metricDet_adjugate {metric : TensorField} {point : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric point) (index : SpatialIndex) :
    partialDerivative index (fun x => (metric x).det) point =
      ∑ i, ∑ j, (metric point).adjugate j i * partialDerivative index (fun x => metric x i j) point := by
  have hentry (i j : SpatialIndex) : HasFDerivAt (𝕜 := ℝ) (fun x => metric x i j)
      (fderiv ℝ (fun x => metric x i j) point) point :=
    ((tensorEntryMap i j).differentiableAt.comp point hmetric).hasFDerivAt
  have hpolynomial := (((((hentry 0 0).mul (hentry 1 1)).mul (hentry 2 2)).sub
    (((hentry 0 0).mul (hentry 1 2)).mul (hentry 2 1))).sub
      (((hentry 0 1).mul (hentry 1 0)).mul (hentry 2 2))).add
        (((hentry 0 1).mul (hentry 1 2)).mul (hentry 2 0))
  have hpolynomial := (hpolynomial.add (((hentry 0 2).mul (hentry 1 0)).mul (hentry 2 1))).sub
    (((hentry 0 2).mul (hentry 1 1)).mul (hentry 2 0))
  have hdet := hpolynomial.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => Matrix.det_fin_three (metric x))
  unfold partialDerivative
  rw [hdet.fderiv]
  simp [Matrix.adjugate_fin_three, Fin.sum_univ_succ, smul_eq_mul]
  ring

theorem partialDerivative_metricDet_inverse {metric : TensorField} {point : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric point) (hdet : (metric point).det ≠ 0) (index : SpatialIndex) :
    partialDerivative index (fun x => (metric x).det) point =
      (metric point).det * ∑ i, ∑ j, (metric point)⁻¹ j i * partialDerivative index (fun x => metric x i j) point := by
  have hinverse (i j : SpatialIndex) : (metric point).adjugate j i =
      (metric point).det * (metric point)⁻¹ j i := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    field_simp [hdet]
  rw [partialDerivative_metricDet_adjugate hmetric index]
  simp_rw [hinverse]
  simp only [Finset.mul_sum, mul_assoc]

theorem partialDerivative_sqrt_metricDet {metric : TensorField} {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : 0 < (metric point).det) (index : SpatialIndex) :
    partialDerivative index (fun x => Real.sqrt (metric x).det) point =
      Real.sqrt (metric point).det / 2 *
        ∑ i, ∑ j, (metric point)⁻¹ j i * partialDerivative index (fun x => metric x i j) point := by
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun x => metric x i j) point :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp point hmetric
  have hdetSmooth := contDiffAt_tensor_det hentry
  have hdensity := (hdetSmooth.sqrt hdet.ne').differentiableAt (by simp)
  have heventually : ∀ᶠ x in 𝓝 point, 0 < (metric x).det :=
    hdetSmooth.continuousAt.eventually (isOpen_Ioi.mem_nhds hdet)
  have hequal : (fun x => Real.sqrt (metric x).det * Real.sqrt (metric x).det) =ᶠ[𝓝 point]
      (fun x => (metric x).det) := by
    filter_upwards [heventually] with x hx
    simpa only [sq] using Real.sq_sqrt hx.le
  have hderivative := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
    hequal.fderiv_eq
  change partialDerivative index (fun x => Real.sqrt (metric x).det * Real.sqrt (metric x).det) point =
    partialDerivative index (fun x => (metric x).det) point at hderivative
  rw [partialDerivative_mul hdensity hdensity index,
    partialDerivative_metricDet_inverse (hmetric.differentiableAt (by simp)) hdet.ne' index] at hderivative
  have hpositive := Real.sqrt_pos.mpr hdet
  apply mul_left_cancel₀ hpositive.ne'
  calc
    _ = (metric point).det *
        (∑ i, ∑ j, (metric point)⁻¹ j i * partialDerivative index (fun x => metric x i j) point) / 2 := by
      linarith
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt hdet.le]
      ring

end

end JSPPenrose
