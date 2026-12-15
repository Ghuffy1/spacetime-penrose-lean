module

public import JSPPenrose.DecayContractions
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Inverse-metric differentiation and quantitative bounds in the elementwise
matrix norm used by the asymptotic decay hypotheses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem norm_covariantTensor_mul_le (A B : CovariantTensor) :
    ‖A * B‖ ≤ 3 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  have h : ‖(A * B) i j‖ ≤ ∑ _k : SpatialIndex, ‖A‖ * ‖B‖ := by
    rw [Matrix.mul_apply]
    apply norm_sum_le_of_le
    intro k _
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm _) (Matrix.norm_apply_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  simpa [Finset.sum_const, mul_assoc] using h

theorem inverse_sub_one_eq (A : CovariantTensor) (hA : A.det ≠ 0) :
    A⁻¹ - 1 = -(A⁻¹ * (A - 1)) := by
  rw [mul_sub, mul_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), neg_sub]

theorem norm_inverse_sub_one_le (A : CovariantTensor) (hA : A.det ≠ 0) :
    ‖A⁻¹ - 1‖ ≤ 3 * ‖A⁻¹‖ * ‖A - 1‖ := by
  rw [inverse_sub_one_eq A hA, norm_neg]
  exact norm_covariantTensor_mul_le _ _

def tensorPartialDerivative (i : SpatialIndex) (field : TensorField) : TensorField :=
  fun x a b => partialDerivative i (fun y => field y a b) x

theorem tensorPartialDerivative_eq_fderiv {field : TensorField} {x : SpatialPoint}
    (hfield : DifferentiableAt ℝ field x) (i : SpatialIndex) :
    tensorPartialDerivative i field x = fderiv ℝ field x (spatialDirection i) := by
  ext a b
  unfold tensorPartialDerivative partialDerivative
  rw [fderiv_apply (differentiableAt_pi.mp hfield a) b, fderiv_apply hfield a]
  rfl

theorem tensorPartialDerivative_norm_le {field : TensorField} {x : SpatialPoint}
    (hfield : DifferentiableAt ℝ field x) (i : SpatialIndex) :
    ‖tensorPartialDerivative i field x‖ ≤ ‖fderiv ℝ field x‖ := by
  rw [tensorPartialDerivative_eq_fderiv hfield i]
  simpa [spatialDirection] using (fderiv ℝ field x).le_opNorm (spatialDirection i)

theorem partialDerivative_sum {ι : Type*} (s : Finset ι) {f : ι → SpatialPoint → ℝ}
    {x : SpatialPoint} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : SpatialIndex) :
    partialDerivative i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, partialDerivative i (f a) x := by
  unfold partialDerivative
  rw [fderiv_fun_sum hf]
  simp

theorem partialDerivative_mul {f g : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : SpatialIndex) :
    partialDerivative i (fun y => f y * g y) x =
      partialDerivative i f x * g x + f x * partialDerivative i g x := by
  unfold partialDerivative
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem tensorPartialDerivative_mul {first second : TensorField} {x : SpatialPoint}
    (hfirst : DifferentiableAt ℝ first x) (hsecond : DifferentiableAt ℝ second x)
    (i : SpatialIndex) :
    tensorPartialDerivative i (fun y => first y * second y) x =
      tensorPartialDerivative i first x * second x + first x * tensorPartialDerivative i second x := by
  have hfirstEntry (a b : SpatialIndex) : DifferentiableAt ℝ (fun y => first y a b) x :=
    (tensorEntryMap a b).differentiableAt.comp x hfirst
  have hsecondEntry (a b : SpatialIndex) : DifferentiableAt ℝ (fun y => second y a b) x :=
    (tensorEntryMap a b).differentiableAt.comp x hsecond
  ext a b
  simp only [tensorPartialDerivative, Matrix.mul_apply, Matrix.add_apply]
  rw [partialDerivative_sum (f := fun k y => first y a k * second y k b)
    Finset.univ (fun k _ => (hfirstEntry a k).mul (hsecondEntry k b)) i]
  simp_rw [partialDerivative_mul (hfirstEntry _ _) (hsecondEntry _ _),
    Finset.sum_add_distrib]

theorem contDiffAt_tensor_det {field : TensorField} {x : SpatialPoint}
    (hfield : ∀ a b, ContDiffAt ℝ ∞ (fun y => field y a b) x) :
    ContDiffAt ℝ ∞ (fun y => (field y).det) x := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun permutation _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => hfield (permutation i) i)

theorem contDiffAt_tensor_adjugate_entry {field : TensorField} {x : SpatialPoint}
    (hfield : ∀ a b, ContDiffAt ℝ ∞ (fun y => field y a b) x) (i j : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => (field y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  apply contDiffAt_tensor_det (field := fun y => (field y).updateRow j (Pi.single i (1 : ℝ)))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using hfield a b

theorem contDiffAt_tensor_inverse {field : TensorField} {x : SpatialPoint}
    (hfield : ContDiffAt ℝ ∞ field x) (hdet : (field x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (field y)⁻¹) x := by
  have hentry (a b : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => field y a b) x :=
    (tensorEntryMap a b).contDiff.contDiffAt.comp x hfield
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffAt_tensor_det hentry).inv hdet).mul
    (contDiffAt_tensor_adjugate_entry hentry i j)

theorem tensorPartialDerivative_inverse {field : TensorField} {x : SpatialPoint}
    (hfield : ContDiffAt ℝ ∞ field x) (hdet : (field x).det ≠ 0) (i : SpatialIndex) :
    tensorPartialDerivative i (fun y => (field y)⁻¹) x =
      -((field x)⁻¹ * tensorPartialDerivative i field x * (field x)⁻¹) := by
  have hdiff := hfield.differentiableAt (by simp)
  have hinverse := (contDiffAt_tensor_inverse hfield hdet).differentiableAt (by simp)
  have hentry (a b : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => field y a b) x :=
    (tensorEntryMap a b).contDiff.contDiffAt.comp x hfield
  have hnonzero : ∀ᶠ y in 𝓝 x, (field y).det ≠ 0 :=
    (contDiffAt_tensor_det hentry).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hdet)
  have hzero : tensorPartialDerivative i (fun y => (field y)⁻¹ * field y) x = 0 := by
    ext a b
    have heq : (fun y => ((field y)⁻¹ * field y) a b) =ᶠ[𝓝 x]
        (fun _ => (1 : CovariantTensor) a b) :=
      hnonzero.mono fun y hy =>
        congrArg (fun A : CovariantTensor => A a b)
          (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy))
    have h := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i)) heq.fderiv_eq
    simpa [tensorPartialDerivative, partialDerivative] using h
  rw [tensorPartialDerivative_mul hinverse hdiff] at hzero
  have hmul := congrArg (fun A : CovariantTensor => A * (field x)⁻¹) hzero
  rw [add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    mul_one, zero_mul] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

theorem norm_tensorPartialDerivative_inverse_le {field : TensorField} {x : SpatialPoint}
    (hfield : ContDiffAt ℝ ∞ field x) (hdet : (field x).det ≠ 0) (i : SpatialIndex) :
    ‖tensorPartialDerivative i (fun y => (field y)⁻¹) x‖ ≤
      9 * ‖(field x)⁻¹‖ ^ 2 * ‖tensorPartialDerivative i field x‖ := by
  rw [tensorPartialDerivative_inverse hfield hdet i, norm_neg]
  calc
    ‖(field x)⁻¹ * tensorPartialDerivative i field x * (field x)⁻¹‖ ≤
        3 * ‖(field x)⁻¹ * tensorPartialDerivative i field x‖ * ‖(field x)⁻¹‖ :=
      norm_covariantTensor_mul_le _ _
    _ ≤ 3 * (3 * ‖(field x)⁻¹‖ * ‖tensorPartialDerivative i field x‖) * ‖(field x)⁻¹‖ := by
      gcongr
      exact norm_covariantTensor_mul_le _ _
    _ = _ := by ring

end

end JSPPenrose
