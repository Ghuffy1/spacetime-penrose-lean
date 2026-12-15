import JSPPenrose.ExteriorSlopeIdentity

/-! An exponential comparison function for either sign of the second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f z : SpatialPoint → ℝ} {x : SpatialPoint} (A : TensorField)

def test (f z : SpatialPoint → ℝ) (s m : ℝ) (y : SpatialPoint) :=
  s * z y + m * W f y

def comparison (f z : SpatialPoint → ℝ) (s m : ℝ) (y : SpatialPoint) :=
  Real.exp (m * test f z s m y)

def strength (B : TensorField) (f z : SpatialPoint → ℝ) (s m : ℝ) (y : SpatialPoint) :=
  m⁻¹ * s * L B z y + L B (W f) y + pair (B y) (grad (test f z s m) y) (grad (test f z s m) y)

theorem test_C2 (hf : ContDiffAt ℝ 3 f x) (hz : ContDiffAt ℝ 2 z x) (s m : ℝ) :
    ContDiffAt ℝ 2 (test f z s m) x :=
  (contDiffAt_const.mul hz).add (contDiffAt_const.mul (W_C2 hf))

theorem comparison_C2 (hf : ContDiffAt ℝ 3 f x) (hz : ContDiffAt ℝ 2 z x) (s m : ℝ) :
    ContDiffAt ℝ 2 (comparison f z s m) x :=
  (contDiffAt_const.mul (test_C2 hf hz s m)).exp

theorem grad_test (hf : ContDiffAt ℝ 3 f x) (hz : ContDiffAt ℝ 2 z x) (s m : ℝ)
    (i : SpatialIndex) :
    grad (test f z s m) x i = s * grad z x i + m * (∑ k, 2 * grad f x k * hess f x i k) := by
  have dz := hz.differentiableAt (by norm_num)
  have dw := (W_C2 hf).differentiableAt (by norm_num)
  have ds : DifferentiableAt ℝ (fun y => s * z y) x := dz.const_mul s
  have dm : DifferentiableAt ℝ (fun y => m * W f y) x := dw.const_mul m
  rw [← grad_W hf]
  unfold test grad
  rw [grad_add ds dm,grad_const_mul dz,grad_const_mul dw]

theorem comparison_identity (hf : ContDiffAt ℝ 3 f x) (hz : ContDiffAt ℝ 2 z x)
    (s m : ℝ) (hm : m ≠ 0) :
    L A (comparison f z s m) x = comparison f z s m x * m^2 * strength A f z s m x := by
  have ht := test_C2 hf hz s m
  have h : ContDiffAt ℝ 2 (fun y => m * test f z s m y) x := contDiffAt_const.mul ht
  have e : grad (fun y => m * test f z s m y) x = m • grad (test f z s m) x :=
    funext (grad_const_mul (ht.differentiableAt (by norm_num)) m)
  have a : ContDiffAt ℝ 2 (fun y => s * z y) x := contDiffAt_const.mul hz
  have b : ContDiffAt ℝ 2 (fun y => m * W f y) x := contDiffAt_const.mul (W_C2 hf)
  have t : L A (test f z s m) x = s * L A z x + m * L A (W f) x := by
    unfold test
    rw [L_add A a b,L_const_mul A hz,L_const_mul A (W_C2 hf)]
  unfold comparison strength
  rw [L_exp A h,e,pair_smul_both,L_const_mul A ht,t]
  field_simp

end JSPPenrose.FixedProfileJet.Exterior
