import JSPPenrose.ExteriorFirstDerivative

/-! Linearity at a point and the exponential rule for the exterior principal operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f z : SpatialPoint → ℝ} {x : SpatialPoint} (A : TensorField)

theorem partial_diff (hf : ContDiffAt ℝ 2 f x) (k : SpatialIndex) :
    DifferentiableAt ℝ (partialD k f) x :=
  ((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem nearby_diff (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m:=1) (by norm_num)).eventually (by norm_num)).mono
    fun _ h => h.differentiableAt one_ne_zero

theorem grad_congr {y : SpatialPoint} (e : f =ᶠ[𝓝 y] z) (i : SpatialIndex) :
    partialD i f y = partialD i z y := by
  unfold partialD
  rw [e.fderiv_eq]

theorem L_sum {ι : Type*} [Fintype ι] {u : ι → SpatialPoint → ℝ}
    (hu : ∀ k, ContDiffAt ℝ 2 (u k) x) :
    L A (fun y => ∑ k, u k y) x = ∑ k, L A (u k) x := by
  have e (j : SpatialIndex) : partialD j (fun y => ∑ k, u k y) =ᶠ[𝓝 x]
      (fun y => ∑ k, partialD j (u k) y) := by
    filter_upwards [eventually_all.mpr (fun k => nearby_diff (hu k))] with y hy
    exact grad_sum hy j
  unfold L hess
  rw [Finset.sum_comm (f:=fun k i => ∑ j, A x i j * partialD i (partialD j (u k)) x)]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [grad_congr (e j),grad_sum (fun k => partial_diff (hu k) j),Finset.mul_sum]

theorem L_add (hf : ContDiffAt ℝ 2 f x) (hz : ContDiffAt ℝ 2 z x) :
    L A (fun y => f y + z y) x = L A f x + L A z x := by
  have e (j : SpatialIndex) : partialD j (fun y => f y + z y) =ᶠ[𝓝 x]
      (fun y => partialD j f y + partialD j z y) := by
    filter_upwards [nearby_diff hf,nearby_diff hz] with y u v
    exact grad_add u v j
  have e' (i j : SpatialIndex) : hess (fun y => f y + z y) x i j =
      hess f x i j + hess z x i j :=
    (grad_congr (e j) i).trans (grad_add (partial_diff hf j) (partial_diff hz j) i)
  simp only [L,e',mul_add,Finset.sum_add_distrib]

theorem grad_const_mul (hf : DifferentiableAt ℝ f x) (c : ℝ) (k : SpatialIndex) :
    partialD k (fun y => c * f y) x = c * partialD k f x := by
  unfold partialD
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  rfl

theorem L_const_mul (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    L A (fun y => c * f y) x = c * L A f x := by
  have e (j : SpatialIndex) : partialD j (fun y => c * f y) =ᶠ[𝓝 x]
      (fun y => c * partialD j f y) :=
    (nearby_diff hf).mono fun _ h => grad_const_mul h c j
  simp only [L,hess,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [grad_congr (e j),grad_const_mul (partial_diff hf j),mul_left_comm]

theorem grad_exp (hf : DifferentiableAt ℝ f x) (k : SpatialIndex) :
    partialD k (fun y => Real.exp (f y)) x = Real.exp (f x) * partialD k f x := by
  unfold partialD
  rw [hf.hasFDerivAt.exp.fderiv]
  rfl

theorem L_exp (hf : ContDiffAt ℝ 2 f x) :
    L A (fun y => Real.exp (f y)) x =
      Real.exp (f x) * (L A f x + pair (A x) (grad f x) (grad f x)) := by
  have e (j : SpatialIndex) : partialD j (fun y => Real.exp (f y)) =ᶠ[𝓝 x]
      (fun y => Real.exp (f y) * partialD j f y) :=
    (nearby_diff hf).mono fun _ h => grad_exp h j
  have hr := hf.differentiableAt (by norm_num)
  simp only [L,hess,pair,grad,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [grad_congr (e j),grad_mul hr.exp (partial_diff hf j),grad_exp hr]
  ring

end JSPPenrose.FixedProfileJet.Exterior
