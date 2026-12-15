module

public import JSPPenrose.MomentumIntegrability

/-!
Pointwise estimates for the difference between the ordinary momentum-flux
divergence and the covariant momentum constraint.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

theorem norm_partialDerivative_tensorTrace_le {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) {bound derivativeBound : ℝ}
    (hbound : 0 ≤ bound) (hinverse : ‖(metric x)⁻¹‖ ≤ 2)
    (hpartial : ∀ i, ‖tensorPartialDerivative i (fun y => (metric y)⁻¹) x‖ ≤ bound)
    (htensorBound : ‖tensor x‖ ≤ bound) (hderivative : ‖fderiv ℝ tensor x‖ ≤ derivativeBound)
    (i : SpatialIndex) :
    ‖partialDerivative i (tensorTrace metric tensor) x‖ ≤ 9 * (bound ^ 2 + 2 * derivativeBound) := by
  rw [partialDerivative_tensorTrace hmetric htensor hdet]
  apply norm_spatialDoubleSum_le
  intro a b
  have hA : ‖(metric x)⁻¹ a b‖ ≤ 2 := (Matrix.norm_apply_le_norm _).trans hinverse
  have hDA : ‖partialDerivative i (fun y => (metric y)⁻¹ a b) x‖ ≤ bound :=
    (Matrix.norm_apply_le_norm (tensorPartialDerivative i (fun y => (metric y)⁻¹) x)).trans (hpartial i)
  have hK : ‖tensor x a b‖ ≤ bound := (Matrix.norm_apply_le_norm _).trans htensorBound
  have hDK : ‖partialDerivative i (fun y => tensor y a b) x‖ ≤ derivativeBound :=
    (norm_partialDerivative_tensorEntry_le (htensor.differentiableAt (by simp)) i a b).trans hderivative
  calc
    _ ≤ ‖partialDerivative i (fun y => (metric y)⁻¹ a b) x * tensor x a b‖ +
        ‖(metric x)⁻¹ a b * partialDerivative i (fun y => tensor y a b) x‖ := norm_add_le _ _
    _ ≤ bound ^ 2 + 2 * derivativeBound := by
      simp only [norm_mul, pow_two]
      exact add_le_add (mul_le_mul hDA hK (norm_nonneg _) hbound)
        (mul_le_mul hA hDK (norm_nonneg _) (by norm_num))

theorem norm_momentumFluxRemainder_le {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) {gap bound derivativeBound : ℝ}
    (hgap : 0 ≤ gap) (hbound : 0 ≤ bound)
    (hinverse : ‖(metric x)⁻¹‖ ≤ 2)
    (hinverseGap : ‖(metric x)⁻¹ - 1‖ ≤ gap) (hmetricGap : ‖metric x - 1‖ ≤ gap)
    (hmetricDerivative : ‖fderiv ℝ metric x‖ ≤ bound)
    (hinverseDerivative : ∀ i, ‖tensorPartialDerivative i (fun y => (metric y)⁻¹) x‖ ≤ bound)
    (hconnection : ∀ a i j, ‖coordinateChristoffel metric x a i j‖ ≤ bound)
    (htensorBound : ‖tensor x‖ ≤ bound) (htensorDerivative : ‖fderiv ℝ tensor x‖ ≤ derivativeBound)
    (i : SpatialIndex) :
    ‖momentumFluxRemainder metric tensor x i‖ ≤
      63 * gap * derivativeBound + 27 * gap * bound ^ 2 + 162 * bound ^ 2 := by
  have hK (a b : SpatialIndex) : ‖tensor x a b‖ ≤ bound :=
    (Matrix.norm_apply_le_norm _).trans htensorBound
  have hDK (a b c : SpatialIndex) : ‖partialDerivative a (fun y => tensor y b c) x‖ ≤ derivativeBound :=
    (norm_partialDerivative_tensorEntry_le (htensor.differentiableAt (by simp)) a b c).trans htensorDerivative
  have hDg (a b c : SpatialIndex) : ‖partialDerivative a (fun y => metric y b c) x‖ ≤ bound :=
    (norm_partialDerivative_tensorEntry_le (hmetric.differentiableAt (by simp)) a b c).trans hmetricDerivative
  have htrace := norm_partialDerivative_tensorTrace_le hmetric htensor hdet hbound hinverse
    hinverseDerivative htensorBound htensorDerivative
  have hfirst : ‖∑ a, ∑ b, ((metric x)⁻¹ - 1) a b *
      partialDerivative a (fun y => tensor y b i) x‖ ≤ 9 * (gap * derivativeBound) := by
    apply norm_spatialDoubleSum_le
    intro a b
    rw [norm_mul]
    exact mul_le_mul ((Matrix.norm_apply_le_norm _).trans hinverseGap) (hDK a b i)
      (norm_nonneg _) hgap
  have hproduct (a b c d e : SpatialIndex) :
      ‖coordinateChristoffel metric x a b c * tensor x d e‖ ≤ bound ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hconnection a b c) (hK d e) (norm_nonneg _) hbound
  have hconnectionTerm : ‖∑ a, ∑ b, (metric x)⁻¹ a b *
      ((∑ c, coordinateChristoffel metric x c a b * tensor x c i) +
        ∑ c, coordinateChristoffel metric x c a i * tensor x b c)‖ ≤ 108 * bound ^ 2 := by
    calc
      _ ≤ 9 * (12 * bound ^ 2) := by
        apply norm_spatialDoubleSum_le
        intro a b
        have hleft : ‖∑ c, coordinateChristoffel metric x c a b * tensor x c i‖ ≤ 3 * bound ^ 2 := by
          calc
            _ ≤ ∑ _c : SpatialIndex, bound ^ 2 :=
              norm_sum_le_of_le _ (fun c _ => hproduct c a b c i)
            _ = _ := by simp [Finset.sum_const]
        have hright : ‖∑ c, coordinateChristoffel metric x c a i * tensor x b c‖ ≤ 3 * bound ^ 2 := by
          calc
            _ ≤ ∑ _c : SpatialIndex, bound ^ 2 :=
              norm_sum_le_of_le _ (fun c _ => hproduct c a i b c)
            _ = _ := by simp [Finset.sum_const]
        rw [norm_mul]
        calc
          _ ≤ 2 * (3 * bound ^ 2 + 3 * bound ^ 2) :=
            mul_le_mul ((Matrix.norm_apply_le_norm _).trans hinverse)
              ((norm_add_le _ _).trans (add_le_add hleft hright)) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      _ = _ := by ring
  have htraceTerm : ‖∑ j, (metric x - 1) j i * partialDerivative j (tensorTrace metric tensor) x‖ ≤
      27 * gap * (bound ^ 2 + 2 * derivativeBound) := by
    calc
      _ ≤ ∑ _j : SpatialIndex, gap * (9 * (bound ^ 2 + 2 * derivativeBound)) := by
        apply norm_sum_le_of_le
        intro j _
        rw [norm_mul]
        exact mul_le_mul ((Matrix.norm_apply_le_norm _).trans hmetricGap) (htrace j)
          (norm_nonneg _) hgap
      _ = _ := by simp [Finset.sum_const]; ring
  have hlast : ‖tensorTrace metric tensor x *
      (∑ j, partialDerivative j (fun y => metric y j i) x)‖ ≤ 54 * bound ^ 2 := by
    have htraceValue : ‖tensorTrace metric tensor x‖ ≤ 18 * bound := by
      apply (norm_tensorTrace_le metric tensor x).trans
      nlinarith [mul_le_mul hinverse htensorBound (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum : ‖∑ j, partialDerivative j (fun y => metric y j i) x‖ ≤ 3 * bound := by
      calc
        _ ≤ ∑ _j : SpatialIndex, bound := norm_sum_le_of_le _ (fun j _ => hDg j j i)
        _ = _ := by simp [Finset.sum_const]
    rw [norm_mul]
    calc
      _ ≤ (18 * bound) * (3 * bound) := mul_le_mul htraceValue hsum (norm_nonneg _) (by positivity)
      _ = _ := by ring
  unfold momentumFluxRemainder
  calc
    _ ≤ ‖-(∑ a, ∑ b, ((metric x)⁻¹ - 1) a b * partialDerivative a (fun y => tensor y b i) x) +
          (∑ a, ∑ b, (metric x)⁻¹ a b *
            ((∑ c, coordinateChristoffel metric x c a b * tensor x c i) +
              ∑ c, coordinateChristoffel metric x c a i * tensor x b c)) -
          (∑ j, (metric x - 1) j i * partialDerivative j (tensorTrace metric tensor) x)‖ +
        ‖tensorTrace metric tensor x * (∑ j, partialDerivative j (fun y => metric y j i) x)‖ := norm_sub_le _ _
    _ ≤ ((9 * (gap * derivativeBound) + 108 * bound ^ 2) +
        27 * gap * (bound ^ 2 + 2 * derivativeBound)) + 54 * bound ^ 2 := by
      apply add_le_add _ hlast
      apply (norm_sub_le _ _).trans
      apply add_le_add _ htraceTerm
      apply (norm_add_le _ _).trans
      rw [norm_neg]
      exact add_le_add hfirst hconnectionTerm
    _ = _ := by ring

theorem contDiffAt_momentumFluxRemainder {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => momentumFluxRemainder metric tensor y i) x := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hA (a b : SpatialIndex) := (tensorEntryMap a b).contDiff.contDiffAt.comp x hinverse
  have hg (a b : SpatialIndex) := (tensorEntryMap a b).contDiff.contDiffAt.comp x hmetric
  have hK (a b : SpatialIndex) := (tensorEntryMap a b).contDiff.contDiffAt.comp x htensor
  have hDK (a b c : SpatialIndex) : ContDiffAt ℝ ∞ (partialDerivative a (fun y => tensor y b c)) x :=
    ((hK b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hDg (a b c : SpatialIndex) : ContDiffAt ℝ ∞ (partialDerivative a (fun y => metric y b c)) x :=
    ((hg b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have ht := contDiffAt_tensorTrace hmetric htensor hdet
  have hDt (j : SpatialIndex) : ContDiffAt ℝ ∞ (partialDerivative j (tensorTrace metric tensor)) x :=
    (ht.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hΓ (a b c : SpatialIndex) := contDiffAt_coordinateChristoffel hmetric hdet a b c
  unfold momentumFluxRemainder
  simp only [Matrix.sub_apply]
  exact (((ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    ((hA a b).sub contDiffAt_const).mul (hDK a b i)).neg.add
      (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        (hA a b).mul ((ContDiffAt.sum fun c _ => (hΓ c a b).mul (hK c i)).add
          (ContDiffAt.sum fun c _ => (hΓ c a i).mul (hK b c))))).sub
    (ContDiffAt.sum fun j _ => ((hg j i).sub contDiffAt_const).mul (hDt j))).sub
    (ht.mul (ContDiffAt.sum fun j _ => hDg j j i))

end

end JSPPenrose
