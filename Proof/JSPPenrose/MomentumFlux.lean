module

public import JSPPenrose.ADMEnergyExistence

/-!
The trace-reversed momentum flux and its ordinary coordinate divergence.
The remainder compares this divergence with the covariant momentum constraint.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

theorem contDiffAt_tensorTrace {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) : ContDiffAt ℝ ∞ (tensorTrace metric tensor) x := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  unfold tensorTrace
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro b _
  exact ((tensorEntryMap a b).contDiff.contDiffAt.comp x hinverse).mul
    ((tensorEntryMap a b).contDiff.contDiffAt.comp x htensor)

theorem partialDerivative_tensorTrace {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i : SpatialIndex) :
    partialDerivative i (tensorTrace metric tensor) x =
      ∑ a, ∑ b, (partialDerivative i (fun y => (metric y)⁻¹ a b) x * tensor x a b +
        (metric x)⁻¹ a b * partialDerivative i (fun y => tensor y a b) x) := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  exact partialDerivative_doubleSum_mul
    (fun a b => ((tensorEntryMap a b).contDiff.contDiffAt.comp x hinverse).differentiableAt (by simp))
    (fun a b => ((tensorEntryMap a b).contDiff.contDiffAt.comp x htensor).differentiableAt (by simp)) i

theorem contDiffAt_momentumDensity {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => momentumDensity metric tensor y i) x := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hA (a b : SpatialIndex) := (tensorEntryMap a b).contDiff.contDiffAt.comp x hinverse
  have hK (a b : SpatialIndex) := (tensorEntryMap a b).contDiff.contDiffAt.comp x htensor
  have hΓ (a b c : SpatialIndex) := contDiffAt_coordinateChristoffel hmetric hdet a b c
  have hpartial (a b c : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative a (fun y => tensor y b c)) x :=
    ((hK b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have htracePartial : ContDiffAt ℝ ∞ (partialDerivative i (tensorTrace metric tensor)) x :=
    ((contDiffAt_tensorTrace hmetric htensor hdet).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const
  unfold momentumDensity tensorDivergence
  apply ContDiffAt.sub _ htracePartial
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro b _
  exact (hA a b).mul (((hpartial a b i).sub
    (ContDiffAt.sum fun c _ => (hΓ c a b).mul (hK c i))).sub
      (ContDiffAt.sum fun c _ => (hΓ c a i).mul (hK b c)))

def momentumFluxVector (metric tensor : TensorField) (i : SpatialIndex)
    (x : SpatialPoint) : CartesianPoint :=
  fun j => tensor x j i - tensorTrace metric tensor x * metric x j i

theorem contDiffAt_momentumFluxVector {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i : SpatialIndex) :
    ContDiffAt ℝ ∞ (momentumFluxVector metric tensor i) x := by
  apply contDiffAt_pi.mpr
  intro j
  exact ((tensorEntryMap j i).contDiff.contDiffAt.comp x htensor).sub
    ((contDiffAt_tensorTrace hmetric htensor hdet).mul
      ((tensorEntryMap j i).contDiff.contDiffAt.comp x hmetric))

theorem momentumFluxIntegrand_eq_radialContraction {metric tensor : TensorField}
    {x : SpatialPoint} (hmetric : ∀ i j, metric x i j = metric x j i)
    (htensor : ∀ i j, tensor x i j = tensor x j i) (i : SpatialIndex) :
    momentumFluxIntegrand metric tensor i x = radialContraction (momentumFluxVector metric tensor i) x := by
  unfold momentumFluxIntegrand radialContraction momentumFluxVector
  apply Finset.sum_congr rfl
  intro j _
  rw [htensor i j, hmetric i j]

theorem partialDerivative_momentumFluxVector {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i j : SpatialIndex) :
    partialDerivative j (fun y => momentumFluxVector metric tensor i y j) x =
      partialDerivative j (fun y => tensor y j i) x -
        (partialDerivative j (tensorTrace metric tensor) x * metric x j i +
          tensorTrace metric tensor x * partialDerivative j (fun y => metric y j i) x) := by
  have ht := (contDiffAt_tensorTrace hmetric htensor hdet).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun y => metric y j i) x :=
    ((tensorEntryMap j i).contDiff.contDiffAt.comp x hmetric).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ (fun y => tensor y j i) x :=
    ((tensorEntryMap j i).contDiff.contDiffAt.comp x htensor).differentiableAt (by simp)
  have hproduct : DifferentiableAt ℝ
      (fun y => tensorTrace metric tensor y * metric y j i) x := ht.mul hg
  unfold momentumFluxVector
  rw [partialDerivative_sub (g := fun y => tensorTrace metric tensor y * metric y j i)
    hk hproduct, partialDerivative_mul ht hg]

theorem spatialDivergence_momentumFluxVector {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i : SpatialIndex) :
    spatialDivergence (momentumFluxVector metric tensor i) x =
      (∑ j, partialDerivative j (fun y => tensor y j i) x) -
        (∑ j, metric x j i * partialDerivative j (tensorTrace metric tensor) x) -
        tensorTrace metric tensor x * (∑ j, partialDerivative j (fun y => metric y j i) x) := by
  have hfield := (contDiffAt_momentumFluxVector hmetric htensor hdet i).differentiableAt (by simp)
  have hcomponent (j : SpatialIndex) :
      fderiv ℝ (momentumFluxVector metric tensor i) x (spatialDirection j) j =
        partialDerivative j (fun y => momentumFluxVector metric tensor i y j) x := by
    unfold partialDerivative
    rw [fderiv_apply hfield j]
    rfl
  unfold spatialDivergence
  simp_rw [hcomponent, partialDerivative_momentumFluxVector hmetric htensor hdet]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hcomm : (∑ j, partialDerivative j (tensorTrace metric tensor) x * metric x j i) =
      ∑ j, metric x j i * partialDerivative j (tensorTrace metric tensor) x := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcomm]
  ring

def momentumFluxRemainder (metric tensor : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) : ℝ :=
  -(∑ a, ∑ b, ((metric x)⁻¹ - 1) a b * partialDerivative a (fun y => tensor y b i) x) +
    (∑ a, ∑ b, (metric x)⁻¹ a b *
      ((∑ c, coordinateChristoffel metric x c a b * tensor x c i) +
        ∑ c, coordinateChristoffel metric x c a i * tensor x b c)) -
    (∑ j, (metric x - 1) j i * partialDerivative j (tensorTrace metric tensor) x) -
    tensorTrace metric tensor x * (∑ j, partialDerivative j (fun y => metric y j i) x)

theorem spatialDivergence_momentumFlux_eq_constraint_add_remainder
    {metric tensor : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (htensor : ContDiffAt ℝ ∞ tensor x)
    (hdet : (metric x).det ≠ 0) (i : SpatialIndex) :
    spatialDivergence (momentumFluxVector metric tensor i) x =
      momentumDensity metric tensor x i + momentumFluxRemainder metric tensor x i := by
  have hinverse : (∑ a, ∑ b, ((metric x)⁻¹ - 1) a b *
      partialDerivative a (fun y => tensor y b i) x) =
      (∑ a, ∑ b, (metric x)⁻¹ a b * partialDerivative a (fun y => tensor y b i) x) -
        ∑ a, partialDerivative a (fun y => tensor y a i) x := by
    simp [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  have hmetricTrace : (∑ j, (metric x - 1) j i *
      partialDerivative j (tensorTrace metric tensor) x) =
      (∑ j, metric x j i * partialDerivative j (tensorTrace metric tensor) x) -
        partialDerivative i (tensorTrace metric tensor) x := by
    simp [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  rw [spatialDivergence_momentumFluxVector hmetric htensor hdet]
  unfold momentumDensity tensorDivergence momentumFluxRemainder
  rw [hinverse, hmetricTrace]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end

end JSPPenrose
