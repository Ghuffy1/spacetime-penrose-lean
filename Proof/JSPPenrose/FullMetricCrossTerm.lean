import JSPPenrose.SeamJetBasics
import JSPPenrose.SeamMomentumFacts
import JSPPenrose.SeamCompactMargins
import JSPPenrose.GaussianSpatialDividedDifference
import JSPPenrose.FullMetricMomentum
import JSPPenrose.GaussianMomentumInterpolation

/-!
The inverse-row contribution to the derivative of a smoothed momentum tensor.
The complete inverse row is retained. Its contraction with the seam jump
vanishes at the normalized seam and has a smooth divided difference.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def fullNormalRowContraction (metric difference : CovariantTensor) (index : SpatialIndex) : ℝ :=
  ∑ row, metric⁻¹ 0 row * difference row index

def fullInverseRowCorrection (reference metric metricDifference momentumDifference : CovariantTensor)
    (index : SpatialIndex) : ℝ :=
  ∑ row, (metric⁻¹ * metricDifference * reference⁻¹) 0 row * momentumDifference row index

theorem fullTensorDivergenceJet_normal_first (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor) (tensor difference : CovariantTensor)
    (tensorFirst : SpatialIndex → CovariantTensor) (coefficient : ℝ) (index : SpatialIndex) :
    fullTensorDivergenceJet metric metricFirst tensor
        (fun direction => tensorFirst direction +
          (coefficient * (spatialDirection direction) 0) • difference) index =
      fullTensorDivergenceJet metric metricFirst tensor tensorFirst index +
        coefficient * fullNormalRowContraction metric difference index := by
  rw [fullTensorDivergenceJet_add_first]
  congr 1
  simp only [fullNormalRowContraction, Fin.sum_univ_succ, spatialDirection,
    PiLp.single_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring

theorem fullInversePerturbation (reference difference : CovariantTensor) (weight : ℝ)
    (hreference : reference.det ≠ 0) (hmetric : (reference + weight • difference).det ≠ 0) :
    (reference + weight • difference)⁻¹ = reference⁻¹ -
      weight • ((reference + weight • difference)⁻¹ * difference * reference⁻¹) := by
  let metric := reference + weight • difference
  have hinverse : metric⁻¹ * reference = 1 - weight • (metric⁻¹ * difference) := by
    have hproduct := Matrix.nonsing_inv_mul metric (isUnit_iff_ne_zero.mpr hmetric)
    change metric⁻¹ * (reference + weight • difference) = 1 at hproduct
    rw [mul_add, Matrix.mul_smul] at hproduct
    exact eq_sub_of_add_eq hproduct
  have hright := congrArg (fun matrix : CovariantTensor => matrix * reference⁻¹) hinverse
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv reference (isUnit_iff_ne_zero.mpr hreference),
    mul_one, sub_mul, one_mul, Matrix.smul_mul] at hright
  exact hright

theorem fullNormalRowContraction_perturbation
    (reference metricDifference momentumDifference : CovariantTensor) (weight : ℝ)
    (hreference : reference.det ≠ 0) (hmetric : (reference + weight • metricDifference).det ≠ 0)
    (index : SpatialIndex) :
    fullNormalRowContraction (reference + weight • metricDifference) momentumDifference index =
      fullNormalRowContraction reference momentumDifference index -
        weight * fullInverseRowCorrection reference (reference + weight • metricDifference)
          metricDifference momentumDifference index := by
  rw [fullNormalRowContraction, fullInversePerturbation reference metricDifference weight hreference hmetric]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, fullNormalRowContraction, fullInverseRowCorrection, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun row _ => by ring

theorem fullNormalRowContraction_at_seam (metric : CovariantTensor)
    (hrow : ∀ row, metric⁻¹ 0 row = if row = 0 then 1 else 0)
    (difference : CovariantTensor) (hmatch : ∀ index, difference 0 index = 0)
    (index : SpatialIndex) : fullNormalRowContraction metric difference index = 0 := by
  simp only [fullNormalRowContraction, hrow, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hmatch]

def fullReferenceNormalRow (reference difference : TensorField) : SpatialPoint → SpatialIndex → ℝ :=
  fun point index => fullNormalRowContraction (reference point) (difference point) index

def fullReferenceNormalQuotient (reference difference : TensorField) : SpatialPoint → SpatialIndex → ℝ :=
  gaussianSpatialDividedDifference (fullReferenceNormalRow reference difference)

theorem fullReferenceNormalRow_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hdet : ∀ point, (reference point).det ≠ 0) :
    ContDiff ℝ ∞ (fullReferenceNormalRow reference difference) := by
  have hinverse : ContDiff ℝ ∞ (fun point => (reference point)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun point => contDiffAt_tensor_inverse hreference.contDiffAt (hdet point)
  apply contDiff_pi.mpr
  intro index
  change ContDiff ℝ ∞ (fun x => ∑ row, (reference x)⁻¹ 0 row * difference x row index)
  apply ContDiff.sum
  intro row _
  exact ((tensorEntryMap 0 row).contDiff.comp hinverse).mul
    ((tensorEntryMap row index).contDiff.comp hdifference)

theorem fullReferenceNormalQuotient_contDiff (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hdet : ∀ point, (reference point).det ≠ 0) :
    ContDiff ℝ ∞ (fullReferenceNormalQuotient reference difference) :=
  gaussianSpatialDividedDifference_contDiff _
    (fullReferenceNormalRow_contDiff reference difference hreference hdifference hdet)

theorem fullReferenceNormalQuotient_identity (reference difference : TensorField)
    (hreference : ContDiff ℝ ∞ reference) (hdifference : ContDiff ℝ ∞ difference)
    (hdet : ∀ point, (reference point).det ≠ 0)
    (hrow : ∀ point row, (reference (leafInclusion 0 point))⁻¹ 0 row = if row = 0 then 1 else 0)
    (hmatch : ∀ point index, difference (leafInclusion 0 point) 0 index = 0)
    (point : SpatialPoint) (index : SpatialIndex) :
    point 0 * fullReferenceNormalQuotient reference difference point index =
      fullNormalRowContraction (reference point) (difference point) index := by
  have hzero : ∀ point, fullReferenceNormalRow reference difference (leafInclusion 0 point) = 0 := by
    intro point
    funext index
    exact fullNormalRowContraction_at_seam _ (hrow point) _ (hmatch point) index
  have h := congrFun (gaussianSpatialDividedDifference_identity
    (fullReferenceNormalRow reference difference)
    (fullReferenceNormalRow_contDiff reference difference hreference hdifference hdet) hzero point) index
  simpa only [Pi.smul_apply, smul_eq_mul] using! h

theorem fullScaledNormalRowContraction (reference metricDifference momentumDifference : CovariantTensor)
    (quotient : SpatialIndex → ℝ) (scale time cutoff cutoffDerivative : ℝ)
    (hscale : scale ≠ 0) (hreference : reference.det ≠ 0)
    (hmetric : (reference + (scale⁻¹ * cutoff) • metricDifference).det ≠ 0)
    (hquotient : ∀ index, time * quotient index =
      fullNormalRowContraction reference momentumDifference index) (index : SpatialIndex) :
    (scale * cutoffDerivative) *
        fullNormalRowContraction (reference + (scale⁻¹ * cutoff) • metricDifference)
          momentumDifference index =
      ((scale * time) * cutoffDerivative) * quotient index -
        (cutoff * cutoffDerivative) *
          fullInverseRowCorrection reference (reference + (scale⁻¹ * cutoff) • metricDifference)
            metricDifference momentumDifference index := by
  rw [fullNormalRowContraction_perturbation reference metricDifference momentumDifference
    (scale⁻¹ * cutoff) hreference hmetric, ← hquotient index]
  have hinverse : scale * scale⁻¹ = 1 := mul_inv_cancel₀ hscale
  calc
    _ = ((scale * time) * cutoffDerivative) * quotient index -
        ((scale * scale⁻¹) * cutoff * cutoffDerivative) *
          fullInverseRowCorrection reference (reference + (scale⁻¹ * cutoff) • metricDifference)
            metricDifference momentumDifference index := by ring
    _ = _ := by rw [hinverse, one_mul]

end

end JSPPenrose.CollarCoordinates
