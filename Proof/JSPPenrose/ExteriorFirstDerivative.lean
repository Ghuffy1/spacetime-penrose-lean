import JSPPenrose.ExteriorEquations

/-! Product and connection terms in the differentiated capillarity equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} {U : Fields} {x : SpatialPoint}

theorem grad_add {f z : SpatialPoint → ℝ} (hf : DifferentiableAt ℝ f x)
    (hz : DifferentiableAt ℝ z x) (k : SpatialIndex) :
    partialD k (fun y => f y + z y) x = partialD k f x + partialD k z x := by
  unfold partialD
  rw [fderiv_fun_add hf hz]
  rfl

theorem grad_mul {f z : SpatialPoint → ℝ} (hf : DifferentiableAt ℝ f x)
    (hz : DifferentiableAt ℝ z x) (k : SpatialIndex) :
    partialD k (fun y => f y * z y) x = partialD k f x * z x + f x * partialD k z x :=
  partialDerivative_mul hf hz k

theorem grad_sum {ι : Type*} [Fintype ι] {f : ι → SpatialPoint → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (k : SpatialIndex) :
    partialD k (fun y => ∑ i, f i y) x = ∑ i, partialD k (f i) x :=
  partialDerivative_sum _ (fun i _ => hf i) k

theorem Parameters.Solves.gamma_diff (h : D.Solves U x) (a i j : SpatialIndex) :
    DifferentiableAt ℝ (fun y => gamma U.g y a i j) x :=
  (contDiffAt_coordinateChristoffel h.metric h.positive.det_pos.ne' a i j).differentiableAt (by simp)

theorem Parameters.Solves.connect_diff (h : D.Solves U x)
    (ha : ContDiffAt ℝ 1 (D.A U) x) (a : SpatialIndex) :
    DifferentiableAt ℝ (fun y => connection (D.A U) U.g y a) x :=
  DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (((tensorEntryMap i j).differentiableAt.comp x (ha.differentiableAt one_ne_zero)).mul
      (h.gamma_diff a i j))

theorem Parameters.Solves.connect_derivative (h : D.Solves U x)
    (ha : ContDiffAt ℝ 1 (D.A U) x) (a k : SpatialIndex) :
    partialD k (fun y => connection (D.A U) U.g y a) x =
      ∑ i, ∑ j, (tensorPartialDerivative k (D.A U) x i j * gamma U.g x a i j +
        D.A U x i j * partialD k (fun y => gamma U.g y a i j) x) := by
  have d (i j : SpatialIndex) : DifferentiableAt ℝ (fun y => D.A U y i j) x :=
    (tensorEntryMap i j).differentiableAt.comp x (ha.differentiableAt one_ne_zero)
  have t (i j : SpatialIndex) : DifferentiableAt ℝ (fun y => D.A U y i j * gamma U.g y a i j) x := (d i j).mul (h.gamma_diff a i j)
  unfold connection
  have t' (i : SpatialIndex) : DifferentiableAt ℝ (fun y => ∑ j, D.A U y i j * gamma U.g y a i j) x :=
    DifferentiableAt.fun_sum (fun j _ => t i j)
  rw [grad_sum t']
  apply Finset.sum_congr rfl
  intro i _
  rw [grad_sum (t i)]
  exact Finset.sum_congr rfl fun j _ => grad_mul (d i j) (h.gamma_diff a i j) k

theorem Parameters.Solves.rhs_derivative (h : D.Solves U x)
    (ha : ContDiffAt ℝ 1 (D.A U) x) (hc : DifferentiableAt ℝ (D.c U) x) (k : SpatialIndex) :
    partialD k (D.firstRhs U) x =
      partialD k (D.c U) x * U.f x + D.c U x * grad U.f x k +
        ∑ i, (partialD k (fun y => connection (D.A U) U.g y i) x * grad U.f x i +
          connection (D.A U) U.g x i * hess U.f x k i) := by
  have hf := h.first.differentiableAt (by norm_num)
  have hd (i : SpatialIndex) : DifferentiableAt ℝ (partialD i U.f) x :=
    ((h.first.fderiv_right (m:=1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have ht (i) : DifferentiableAt ℝ (fun y => connection (D.A U) U.g y i * partialD i U.f y) x :=
    (h.connect_diff ha i).mul (hd i)
  have ht' : DifferentiableAt ℝ (fun y => ∑ i, connection (D.A U) U.g y i * partialD i U.f y) x :=
    DifferentiableAt.fun_sum (fun i _ => ht i)
  have hf' : DifferentiableAt ℝ (fun y => D.c U y * U.f y) x := hc.mul hf
  unfold firstRhs
  rw [grad_add hf' ht',grad_mul hc hf,grad_sum ht]
  exact congrArg₂ (·+·) rfl (Finset.sum_congr rfl fun i _ => grad_mul (h.connect_diff ha i) (hd i) k)

end JSPPenrose.FixedProfileJet.Exterior
