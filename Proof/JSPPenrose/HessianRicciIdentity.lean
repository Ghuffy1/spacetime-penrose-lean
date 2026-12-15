module

public import JSPPenrose.CoordinateCurvatureSymmetry
public import JSPPenrose.CoordinateRicciTrace

/-!
The metric-skew symmetry of the actual Riemann tensor contracts to Ricci.
The resulting formula identifies the momentum of the coordinate Hessian.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

theorem coordinateRiemann_inverse_contraction
    (metric : TensorField) {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 2 metric point) (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (output direction : SpatialIndex) :
    (∑ first, ∑ second, (metric point)⁻¹ first second *
        coordinateRiemannComponent metric point output first direction second) =
      -(∑ index, (metric point)⁻¹ output index * coordinateRicci metric point index direction) := by
  let inverse := (metric point)⁻¹
  let contracted := fun output : SpatialIndex => ∑ first, ∑ second, inverse first second *
    coordinateRiemannComponent metric point output first direction second
  have hsym := hpositive.isHermitian.isSymm
  have hinverse (first second : SpatialIndex) :
      (∑ index, inverse first index * metric point index second) =
        (1 : CovariantTensor) first second := by
    change (inverse * metric point) first second = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')]
  have hfirst (index : SpatialIndex) :
      (∑ first, ∑ second, inverse first second *
        (∑ upper, coordinateRiemannComponent metric point upper first direction second *
          metric point upper index)) =
        ∑ upper, metric point upper index * contracted upper := by
    simp only [Finset.mul_sum, contracted]
    calc
      _ = ∑ first, ∑ upper, ∑ second, inverse first second *
          (coordinateRiemannComponent metric point upper first direction second *
            metric point upper index) := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
      _ = ∑ upper, ∑ first, ∑ second, inverse first second *
          (coordinateRiemannComponent metric point upper first direction second *
            metric point upper index) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro upper _
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        ring
  have hsecond (index : SpatialIndex) :
      (∑ first, ∑ second, inverse first second *
        (∑ upper, metric point second upper *
          coordinateRiemannComponent metric point upper first direction index)) =
        coordinateRicci metric point index direction := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ first, ∑ upper, (∑ second, inverse first second * metric point second upper) *
          coordinateRiemannComponent metric point upper first direction index := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro upper _
        apply Finset.sum_congr rfl
        intro second _
        ring
      _ = ∑ first, coordinateRiemannComponent metric point first first direction index := by
        simp only [hinverse, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      _ = _ := (coordinateRicci_eq_riemann_trace metric point hsymmetric index direction).symm
  have hlowered (index : SpatialIndex) :
      (∑ upper, metric point upper index * contracted upper) =
        -coordinateRicci metric point index direction := by
    have hzero : (∑ first, ∑ second, inverse first second *
        ((∑ upper, coordinateRiemannComponent metric point upper first direction second *
            metric point upper index) +
          ∑ upper, metric point second upper *
            coordinateRiemannComponent metric point upper first direction index)) = 0 := by
      simp_rw [coordinateRiemann_metric_skew metric hmetric hpositive hsymmetric]
      simp
    simp only [mul_add, Finset.sum_add_distrib] at hzero
    rw [hfirst, hsecond] at hzero
    linarith only [hzero]
  have hraise :
      (∑ index, inverse output index * (∑ upper, metric point upper index * contracted upper)) =
        contracted output := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ upper, (∑ index, inverse output index * metric point index upper) * contracted upper := by
        apply Finset.sum_congr rfl
        intro upper _
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro index _
        rw [hsym.apply upper index]
        ring
      _ = _ := by
        simp only [hinverse, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change contracted output = _
  rw [← hraise]
  simp_rw [hlowered]
  simp only [mul_neg, Finset.sum_neg_distrib, inverse]

theorem momentumDensity_coordinateHessian
    (metric : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hmetric : ContDiffAt ℝ 2 metric point) (hscalar : ContDiffAt ℝ 3 scalar point)
    (hpositive : (metric point).PosDef)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (direction : SpatialIndex) :
    momentumDensity metric (coordinateHessian metric scalar) point direction =
      ∑ index, coordinateRicci metric point index direction * coordinateGradient metric scalar point index := by
  rw [momentumDensity_hessian_eq_curvature_contraction metric scalar hmetric hscalar hpositive hsymmetric]
  have hsum :
      (∑ first, ∑ second, ∑ output, (metric point)⁻¹ first second *
        coordinateRiemannComponent metric point output first direction second * partialDerivative output scalar point) =
      ∑ output, (∑ first, ∑ second, (metric point)⁻¹ first second *
        coordinateRiemannComponent metric point output first direction second) * partialDerivative output scalar point := by
    simp only [Finset.sum_mul]
    calc
      _ = ∑ first, ∑ output, ∑ second, (metric point)⁻¹ first second *
          coordinateRiemannComponent metric point output first direction second * partialDerivative output scalar point := by
        apply Finset.sum_congr rfl
        intro first _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hsum]
  simp_rw [coordinateRiemann_inverse_contraction metric hmetric hpositive hsymmetric]
  simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold coordinateGradient
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  apply Finset.sum_congr rfl
  intro output _
  rw [hpositive.inv.isHermitian.isSymm.apply output index]
  ring

end

end JSPPenrose
