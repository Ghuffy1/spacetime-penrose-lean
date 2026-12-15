import JSPPenrose.ExteriorLinearCalculus

/-! Squared Euclidean differential and the identity controlling the full second derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f z : SpatialPoint → ℝ} {x : SpatialPoint} (A : TensorField)

def W (f : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  ∑ k, partialD k f x * partialD k f x

theorem partial_C2 (hf : ContDiffAt ℝ 3 f x) (k : SpatialIndex) :
    ContDiffAt ℝ 2 (partialD k f) x :=
  (hf.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

theorem W_C2 (hf : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 2 (W f) x :=
  ContDiffAt.sum fun k _ => (partial_C2 hf k).mul (partial_C2 hf k)

theorem grad_W (hf : ContDiffAt ℝ 3 f x) (i : SpatialIndex) :
    grad (W f) x i = ∑ k, 2 * grad f x k * hess f x i k := by
  have ht (k) : DifferentiableAt ℝ (partialD k f) x :=
    (partial_C2 hf k).differentiableAt (by norm_num)
  have hu (k) : DifferentiableAt ℝ (fun y => partialD k f y * partialD k f y) x :=
    (ht k).mul (ht k)
  unfold grad W hess
  rw [grad_sum hu]
  apply Finset.sum_congr rfl
  intro k _
  rw [grad_mul (ht k) (ht k)]
  ring

theorem L_square (hf : ContDiffAt ℝ 2 f x) :
    L A (fun y => f y * f y) x =
      2 * (f x * L A f x + pair (A x) (grad f x) (grad f x)) := by
  simp only [L,hess,pair,grad,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [second_partial_product_at hf hf]
  ring

theorem L_W (hf : ContDiffAt ℝ 3 f x) :
    L A (W f) x = ∑ k, 2 * (grad f x k * L A (partialD k f) x +
      pair (A x) (grad (partialD k f) x) (grad (partialD k f) x)) := by
  have hu (k) : ContDiffAt ℝ 2 (fun y => partialD k f y * partialD k f y) x :=
    (partial_C2 hf k).mul (partial_C2 hf k)
  unfold W
  rw [L_sum A hu]
  exact Finset.sum_congr rfl fun k _ => L_square A (partial_C2 hf k)

theorem pair_smul_both (B : CovariantTensor) (p : CartesianPoint) (a : ℝ) :
    pair B (a • p) (a • p) = a^2 * pair B p p := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_flat (p : CartesianPoint) :
    pair 1 p p = ∑ i, (p i)^2 := by
  simp [pair,Matrix.one_apply,ite_mul,sq]

end JSPPenrose.FixedProfileJet.Exterior
